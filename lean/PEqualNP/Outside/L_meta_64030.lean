import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_L_meta_64030

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [0, 1]⟩,
  ⟨GateOp.or, [2, 3]⟩,
  ⟨GateOp.or, [10, 11]⟩,
  ⟨GateOp.or, [5, 6]⟩,
  ⟨GateOp.and, [12, 13]⟩,
  ⟨GateOp.or, [1, 3]⟩,
  ⟨GateOp.and, [15, 7]⟩,
  ⟨GateOp.and, [11, 8]⟩,
  ⟨GateOp.and, [4, 9]⟩,
  ⟨GateOp.or, [14, 16]⟩,
  ⟨GateOp.or, [17, 18]⟩,
  ⟨GateOp.or, [19, 20]⟩
    ],
    output := 21 }

lemma wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma wit_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  intro j hj i hi
  simp only [wit, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [wit, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega

end PEqualNP.Outside.AO2_L_meta_64030

theorem PEqualNP.Outside.L_meta_64030 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280227 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_L_meta_64030.wit, PEqualNP.Outside.AO2_L_meta_64030.wit_mono, PEqualNP.Outside.AO2_L_meta_64030.wit_rb, by decide, by decide⟩
