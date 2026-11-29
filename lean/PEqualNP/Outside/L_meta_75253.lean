import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75253

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.not, [5]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [11, 13]⟩,
      ⟨GateOp.and, [11, 13]⟩,
      ⟨GateOp.or, [8, 13]⟩,
      ⟨GateOp.or, [6, 8]⟩,
      ⟨GateOp.and, [9, 14]⟩,
      ⟨GateOp.and, [0, 17]⟩,
      ⟨GateOp.or, [1, 15]⟩,
      ⟨GateOp.or, [18, 19]⟩,
      ⟨GateOp.and, [16, 20]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.or, [10, 23]⟩]
    output := 24 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 15 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213867 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75253

theorem PEqualNP.Outside.L_meta_75253 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75253.C, PEqualNP.Outside.L_meta_75253.fanInTwo_C, PEqualNP.Outside.L_meta_75253.readsBack_C, PEqualNP.Outside.L_meta_75253.size_C, PEqualNP.Outside.L_meta_75253.rep_C⟩
