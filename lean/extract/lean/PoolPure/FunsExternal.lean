-- Hand-written (Aeneas -split-files): the two core-library functions the copied Rust calls that the Aeneas
-- standard library does not define. FunsExternal_Template.lean (generated, checked by run.sh) leaves them
-- undefined (postulated); this file defines them instead, so no proof rests on an extra postulate. Trusted text:
-- keep it to the Rust semantics and nothing more.
module
public import Aeneas
public import PoolPure.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open pool_pure

/-- `u64::from_ne_bytes`: native byte order. The program runs on SBF, which is little-endian (as are the test hosts,
x86-64 and aarch64), so this is `from_le_bytes`. Modelling assumption: little-endian target. -/
@[rust_fun "core::num::{u64}::from_ne_bytes"]
def core.num.U64.from_ne_bytes (a : Array Std.U8 8#usize) : Result Std.U64 :=
  ok (core.num.U64.from_le_bytes a)

/-- `<Option<T> as PartialEq>::eq`, the derived equality: both `None`, or both `Some` with equal payloads. -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
    {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => ok true
  | some a, some b => cmpPartialEqInst.eq a b
  | _, _ => ok false
