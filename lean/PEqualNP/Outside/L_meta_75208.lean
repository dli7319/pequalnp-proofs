import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75208

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.and, [14]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.or, [19, 20]⟩,
      ⟨GateOp.and, [18, 21]⟩,
      ⟨GateOp.or, [17, 22]⟩,
      ⟨GateOp.and, [4]⟩]
    output := 23 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 15 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75208

theorem PEqualNP.Outside.L_meta_75208 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75208.C, PEqualNP.Outside.L_meta_75208.fanInTwo_C, PEqualNP.Outside.L_meta_75208.readsBack_C, PEqualNP.Outside.L_meta_75208.size_C, PEqualNP.Outside.L_meta_75208.rep_C⟩
