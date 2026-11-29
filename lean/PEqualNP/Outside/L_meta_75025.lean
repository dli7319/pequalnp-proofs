import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75025

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [9]⟩,
      ⟨GateOp.and, [2, 6]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [5, 13]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.or, [4, 14]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.or, [19, 20]⟩]
    output := 21 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 12 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75025

theorem PEqualNP.Outside.L_meta_75025 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75025.C, PEqualNP.Outside.L_meta_75025.fanInTwo_C, PEqualNP.Outside.L_meta_75025.readsBack_C, PEqualNP.Outside.L_meta_75025.size_C, PEqualNP.Outside.L_meta_75025.rep_C⟩
