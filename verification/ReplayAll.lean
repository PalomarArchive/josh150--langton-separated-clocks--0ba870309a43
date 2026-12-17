module

public import Lean
public import Lean.Replay

@[expose] public section
/- Recheck the project declarations in a fresh kernel environment containing
   the library imports only. Run via check.sh. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`R4.Model, `R4.Geometry, `R4.States, `R4.Fold, `R4.Recurrence,
                   `R4.Rate, `R4.Strip, `R4.Exponential, `R4, `Specification, `Bridge, `Existence,
                   `R4.Walk, `R4.Paths, `R4.Moment, `R4.Center, `R4.Sweep, `R4.Clock,
                   `R4.Price, `R4.Sharp, `R4.Binary, `R4.Even, `R4.Attain, `R4.Faces,
                   `Solution, `Nonlinear, `Transfer, `Base, `Axes, `Area, `Lower, `Upper, `OddSpec, `Formula, `ExactOdd, `Prices, `Closed, `Combined, `Comparison, `Rigidity, `AntRigidity,
                   `Registers, `AntSolution]
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    -- Since the module-system port, the public olean alone can contain
    -- an opaque signature. Replay the full declaration from the private part.
    let path ← findOLean mod
    let parts ← readModuleDataParts #[path, path.addExtension "server", path.addExtension "private"]
    for (data, _) in parts do
      for i in data.imports do
        if !modules.contains i.module && !imports.any (·.module == i.module) then
          imports := imports.push i
      for c in data.constants do
        decls := decls.insert c.name c
  let env ← importModules imports {}
  let targets := #[`R4.r4, `auditedR4, `auditedFinite, `auditedSharp, `auditedExact,
                   `LocalDrops.transfer, `LocalDrops.sandwich, `Nonlinear.replace,
                   `Nonlinear.same_optimum, `Nonlinear.root_lower, `Nonlinear.finite,
                   `Nonlinear.sharp, `Nonlinear.exact_even, `Nonlinear.binary_rigid,
                   `Nonlinear.exact_rigid, `R4.Odd.exactOdd, `R4.Prices.evenClosed, `R4.Prices.oddPrices, `Nonlinear.exact_odd, `Nonlinear.odd_rigid, `Compare.shift, `Compare.field, `Compare.inward, `Compare.smoothOut, `Compare.smoothIn, `Compare.smoothGap, `Rigidity.price, `Rigidity.attained, `Rigidity.criterion, `Rigidity.bridge, `Rigidity.antCriterion, `Rigidity.cyclic,
                   `Heterogeneous.replace, `Heterogeneous.optimum, `AntRegisters.specialize,
                   `AntClock.growth, `AntClock.binary, `AntClock.registers, `AntClock.rigidity]
  for t in targets do
    if env.contains t then throw (IO.userError s!"already loaded: {t}")
    unless (decls[t]?).any (fun c => c matches .thmInfo _) do
      throw (IO.userError s!"missing proof body: {t}")
  let checked ← Kernel.Environment.replay decls env.toKernelEnv
  for t in targets do
    unless (checked.find? t).isSome do throw (IO.userError s!"missing theorem: {t}")
  IO.println s!"Kernel replay passed for {targets.size} targets in {modules.size} modules."
