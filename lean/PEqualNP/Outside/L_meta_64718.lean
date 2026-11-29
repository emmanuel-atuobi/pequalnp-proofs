import PEqualNP.Defs

namespace PEqualNP.Outside.AO2_Lmeta64718

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [
  ⟨GateOp.or, [1, 2]⟩,
  ⟨GateOp.or, [3, 10]⟩,
  ⟨GateOp.or, [0, 11]⟩,
  ⟨GateOp.or, [5, 8]⟩,
  ⟨GateOp.or, [5, 9]⟩,
  ⟨GateOp.and, [12, 6]⟩,
  ⟨GateOp.and, [11, 7]⟩,
  ⟨GateOp.and, [3, 13]⟩,
  ⟨GateOp.and, [4, 14]⟩,
  ⟨GateOp.or, [15, 16]⟩,
  ⟨GateOp.or, [19, 17]⟩,
  ⟨GateOp.or, [20, 18]⟩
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

end PEqualNP.Outside.AO2_Lmeta64718

theorem PEqualNP.Outside.L_meta_64718 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323650 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.AO2_Lmeta64718.wit, PEqualNP.Outside.AO2_Lmeta64718.wit_mono, PEqualNP.Outside.AO2_Lmeta64718.wit_rb, by decide, by decide⟩
