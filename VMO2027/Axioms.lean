import VMO2027

/-!
# Axiom audit

Not imported by the root module. Run `lake env lean VMO2027/Axioms.lean`.

1. The command below visits **every** declaration compiled from a `VMO2027.*` module, including
   unlabelled auxiliary lemmas, definitions and compiler-generated ones. It collects, in one shared
   traversal, all axioms that any of them depends on, and fails with an error unless these are among
   `propext`, `Classical.choice` and `Quot.sound`. In particular `sorryAx` and the axiom behind
   `native_decide` are errors.
2. Then `#print axioms` for the main results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut st : CollectAxioms.State := {}
  let mut total := 0
  let mut theorems := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    unless modName.getRoot == `VMO2027 do continue
    for name in data.constNames do
      total := total + 1
      if let some (.thmInfo _) := env.find? name then
        unless name.isInternalDetail do theorems := theorems + 1
      let before := st.axioms.size
      st := (((CollectAxioms.collect name).run env).run st).2
      for ax in st.axioms.extract before st.axioms.size do
        unless allowed.contains ax do
          logError m!"{name} ({modName}) depends on the axiom {ax}"
  logInfo m!"declarations checked: {total} (theorems: {theorems}); all axioms used: {st.axioms}"

#print axioms VMO2027.Ngay1.cau1_a
#print axioms VMO2027.Ngay1.cau1_b
#print axioms VMO2027.Ngay1.T_eq_162_iff
#print axioms VMO2027.Ngay1.cau2_above
#print axioms VMO2027.Ngay1.cau2_both_sides
#print axioms VMO2027.Ngay1.cau3_a
#print axioms VMO2027.Ngay1.cau3_a_values
#print axioms VMO2027.Ngay1.cau3_b
#print axioms VMO2027.Ngay1.cau3_b_boxed
#print axioms VMO2027.Ngay1.cau4_a
#print axioms VMO2027.Ngay1.cau4_b
#print axioms VMO2027.Ngay2.cau5_a
#print axioms VMO2027.Ngay2.cau5_b
#print axioms VMO2027.Ngay2.cau5_b_boxed
#print axioms VMO2027.Ngay2.cau6_a
#print axioms VMO2027.Ngay2.S_eq_U
#print axioms VMO2027.Ngay2.cau6_b
#print axioms VMO2027.Ngay2.cau7
#print axioms VMO2027.Ngay2.cau7_plane
