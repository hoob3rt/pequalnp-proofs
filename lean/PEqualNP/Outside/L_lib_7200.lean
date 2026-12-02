import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7200_aux

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def TT : Nat := (3391992029 : Nat) + (2870301037 : Nat) * 4294967296
def pts : List ℕ := [31, 16, 35, 4, 37, 38, 7, 44, 13, 19, 52, 56, 25, 21, 61]
def wts : List ℕ := [31, 17, 11, 5, 5, 14, 23, 14, 29, 23, 20, 24, 29, 23, 29, 17, 16, 1, 20, 1, 20, 1, 8, 1, 17, 20, 24, 17, 17, 17, 11, 1, 35, 1, 33, 39, 39, 33, 1, 51, 33, 33, 1, 1, 33, 5, 20, 1, 4, 5, 36, 5, 36, 5, 1, 20, 8, 1, 5, 5, 5, 1, 33, 5, 37, 36, 5, 36, 5, 1, 36, 33, 1, 5, 45, 14, 20, 39, 36, 36, 38, 39, 36, 5, 22, 36, 36, 1, 5, 36, 23, 1, 39, 5, 5, 39, 7, 5, 5, 23, 5, 1, 1, 5, 5, 14, 8, 33, 36, 36, 36, 5, 44, 45, 1, 36, 60, 8, 5, 45, 29, 1, 1, 5, 5, 5, 5, 45, 13, 1, 5, 8, 9, 5, 29, 23, 17, 51, 1, 1, 22, 23, 1, 1, 19, 17, 17, 17, 17, 17, 20, 20, 33, 20, 36, 36, 5, 36, 5, 17, 52, 60, 17, 20, 53, 24, 24, 33, 8, 33, 36, 1, 60, 8, 17, 60, 56, 24, 17, 60, 29, 17, 1, 1, 1, 1, 1, 8, 9, 17, 17, 24, 25, 17, 29, 23, 17, 1, 5, 5, 5, 5, 5, 5, 17, 20, 17, 17, 21, 29, 29, 17, 33, 5, 45, 36, 5, 45, 29, 17, 53, 60, 29, 29, 61]
def P (k : Fin 15) : Fin 6 → Bool := fun i => (pts.getD k 0).testBit i
def W (j k : Fin 15) : Fin 6 → Bool := fun i => (wts.getD (j * 15 + k) 0).testBit i
def Mem (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

theorem bit_inj (a b : Bool) (h : ((if a then 1 else 0) : Fin 3) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem mem_span (cube : Fin 6 → Fin 3) (a b q : Fin 6 → Bool) (ha : Mem cube a) (hb : Mem cube b)
    (hq : ∀ i, a i = b i → q i = a i) : Mem cube q := by
  intro i
  rcases ha i with h | h
  · exact Or.inl h
  rcases hb i with h2 | h2
  · exact Or.inl h2
  right
  have e : a i = b i := bit_inj (a i) (b i) (h.symm.trans h2)
  rw [hq i e]
  exact h

theorem h1 : ∀ k : Fin 15, Nat.testBit TT (code (P k)) = true := by decide +kernel

theorem h2 : ∀ j k : Fin 15, j ≠ k → (∀ i : Fin 6, P j i = P k i → W j k i = P j i) ∧
    Nat.testBit TT (code (W j k)) = false := by decide +kernel

theorem main (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 14)
    (hT : ∀ x : Fin 6 → Bool, (Nat.testBit TT (code x) = true ↔ ∃ cube ∈ cover, Mem cube x)) : False := by
  have hc : ∀ k : Fin 15, ∃ c ∈ cover, Mem c (P k) := fun k => (hT (P k)).mp (h1 k)
  choose f hf hfm using hc
  have hlt : Fintype.card cover < Fintype.card (Fin 15) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => (⟨f k, hf k⟩ : cover)) hlt
  have hfe : f j = f k := congrArg Subtype.val he
  have hk : Mem (f j) (P k) := hfe ▸ hfm k
  have hq := mem_span (f j) (P j) (P k) (W j k) (hfm j) hk (h2 j k hjk).1
  have hw := (hT (W j k)).mpr ⟨f j, hf j, hq⟩
  rw [(h2 j k hjk).2] at hw
  exact Bool.false_ne_true hw

end PEqualNP.Outside.L_lib_7200_aux

theorem PEqualNP.Outside.L_lib_7200 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3391992029 : Nat) + (2870301037 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hT⟩ := h
  exact PEqualNP.Outside.L_lib_7200_aux.main cover hcard hT
