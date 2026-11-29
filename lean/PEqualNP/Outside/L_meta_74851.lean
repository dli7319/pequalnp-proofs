import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74851

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.and, [4, 8]⟩,
      ⟨GateOp.or, [6, 13]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [5, 15]⟩,
      ⟨GateOp.or, [11, 16]⟩,
      ⟨GateOp.or, [14, 18]⟩,
      ⟨GateOp.or, [9, 19]⟩,
      ⟨GateOp.or, [1, 17]⟩,
      ⟨GateOp.and, [4, 5]⟩,
      ⟨GateOp.and, [20, 21]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.not, [24]⟩,
      ⟨GateOp.or, [22, 23]⟩,
      ⟨GateOp.or, [25, 26]⟩,
      ⟨GateOp.not, [27]⟩]
    output := 28 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 19 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74851

theorem PEqualNP.Outside.L_meta_74851 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74851.C, PEqualNP.Outside.L_meta_74851.fanInTwo_C, PEqualNP.Outside.L_meta_74851.readsBack_C, PEqualNP.Outside.L_meta_74851.size_C, PEqualNP.Outside.L_meta_74851.rep_C⟩
