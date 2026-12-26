import Critical
import Lean.Util.CollectAxioms

/-! Inspect the checked environment by module of origin, including
private and generated declarations. The shared dependency walk includes
constants occurring in types as well as in proof terms. -/
open Lean

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let mut localNames : Array Name := #[]
  let mut usedModules : NameSet := {}
  let mut proofCount := 0
  for (name,ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let file := env.header.moduleNames[idx.toNat]!
    if file.getRoot != `Critical then continue
    if ci.isAxiom then throwError "Local postulate {name}"
    if let some .thm := getOriginalConstKind? env name then proofCount := proofCount + 1
    localNames := localNames.push name
    usedModules := usedModules.insert file
  let required := #[`Critical.theorem1,`Critical.theorem2,`Critical.theorem3,
    `Critical.theorem4,`Critical.theorem5,`Critical.theorem5Moment,`Critical.theorem5Curve,`Critical.theorem6,
    `Critical.theorem6Closure,`Critical.theorem6Pair,`Critical.theorem7,
    `Critical.theorem7Degree,`Critical.theorem7Bound,`Critical.theorem7Rows,`Critical.Division.derived_orbit,
    `Critical.Division.fixed,`Critical.Correspondence.bound,`Critical.Correspondence.sharp,
    `Critical.Torsion.no_odd,`Critical.Torsion.no_order_nine,`Critical.Torsion.unbranched,
    `Critical.Spectrum.validated,`Critical.Spectrum.five_row,
    `Critical.Saturation.injective_abelianization,`Critical.Interpolation.mass_for_all,
    `Critical.Height.descend,`Critical.Optima.one_block,`Critical.Characters.eigen_sum]
  for key in required do
    unless localNames.contains key do throwError "Missing proof {key}"
  let result := ((localNames.forM CollectAxioms.collect).run env).run {}
  let foundations := [`Classical.choice,`Quot.sound,`propext]
  for dep in result.2.axioms do
    unless foundations.contains dep do throwError "Dependency rejected {dep}"
  logInfo m!"Modules {usedModules.toList.length}, declarations {localNames.size}, theorem entries {proofCount}"
  logInfo m!"Kernel dependencies {result.2.axioms}"

#print axioms Critical.theorem1
#print axioms Critical.theorem2
#print axioms Critical.theorem3
#print axioms Critical.theorem4
#print axioms Critical.theorem5
#print axioms Critical.theorem5Moment
#print axioms Critical.theorem5Curve
#print axioms Critical.Mean.amgm
#print axioms Critical.Mean.payment
#print axioms Critical.theorem6
#print axioms Critical.theorem6Closure
#print axioms Critical.theorem6Pair
#print axioms Critical.theorem7
#print axioms Critical.theorem7Degree
#print axioms Critical.theorem7Bound
#print axioms Critical.theorem7Rows
#print axioms Critical.Orbits.independent
#print axioms Critical.Orbits.quadruple
#print axioms Critical.Division.derived_orbit
#print axioms Critical.Division.fixed
#print axioms Critical.Torsion.unbranched
#print axioms Critical.Torsion.no_odd
#print axioms Critical.Saturation.injective_abelianization
#print axioms Critical.Spectrum.root_order
#print axioms Critical.Spectrum.validated
#print axioms Critical.Interpolation.mass_for_all
#print axioms Critical.Interpolation.packed_bound
#print axioms Critical.Characters.eigen_sum
