module
public import ChordalTough.Faithful

/-! The hypotheses are satisfiable. K5 minus an edge is chordal, noncomplete, and has
    toughness 3/2, attained by the three common neighbours. -/
@[expose] public section
namespace ChordalTough

def K5e : Rel 5 := fun u v => u ≠ v ∧ ¬ (u.val < 2 ∧ v.val < 2)

theorem K5e_simple : Simple K5e :=
  ⟨fun _ h => h.1 rfl, fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2, h'.1⟩⟩⟩

theorem K5e_noncomplete : Noncomplete K5e :=
  ⟨0, 1, by decide, fun h => h.2 (by decide)⟩

theorem K5e_chordal : Chordal K5e := by
  rintro ⟨k, hk, v, inj, adj⟩
  have pair : ∀ a b : Nat, ∀ (ha : a < k) (hb : b < k), a + 1 < b → b < a + 3 → b < 4 →
      (v ⟨a, ha⟩).val < 2 ∧ (v ⟨b, hb⟩).val < 2 := by
    intro a b ha hb h1 h2 h3
    apply Classical.byContradiction
    intro h
    have hne : v ⟨a, ha⟩ ≠ v ⟨b, hb⟩ := fun e => by
      have := Fin.mk.inj (inj _ _ e)
      omega
    have := (adj _ _).mp ⟨hne, h⟩
    unfold Consecutive at this
    simp only at this
    rw [Nat.mod_eq_of_lt (show a + 1 < k by omega)] at this
    rcases this with h | h
    · omega
    · by_cases e : b + 1 = k
      · rw [e, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have p1 := pair 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have p2 := pair 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have d : ∀ a b : Nat, ∀ (ha : a < k) (hb : b < k), a ≠ b →
      (v ⟨a, ha⟩).val ≠ (v ⟨b, hb⟩).val :=
    fun a b ha hb h e => h (Fin.mk.inj (inj _ _ (Fin.ext e)))
  have d1 := d 0 1 (by omega) (by omega) (by omega)
  have d2 := d 0 2 (by omega) (by omega) (by omega)
  have d3 := d 1 2 (by omega) (by omega) (by omega)
  omega

theorem K5e_tough : Tough K5e 3 2 := by
  intro X nd k hk ⟨r, hr, hsep⟩
  have all : ∀ z : Fin 5, 2 ≤ z.val → z ∈ X := by
    intro z hz
    apply Classical.byContradiction
    intro hX
    have to : ∀ u, u ∉ X → Reach K5e X u z := by
      intro u hu
      by_cases e : u = z
      · exact e ▸ .refl hu
      · exact .step (.refl hu) ⟨e, fun h => by omega⟩ hX
    exact hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (fun e => by have := Fin.mk.inj e; omega)
      (Local.trans (to _ (hr _)) (Local.rev K5e_simple (to _ (hr _))))
  have three : [(2 : Fin 5), 3, 4].length ≤ X.length :=
    List.Nodup.length_le_of_subset (by decide) (by
      intro z hz
      apply all
      simp at hz
      rcases hz with rfl | rfl | rfl <;> decide)
  have small : ∀ i, (r i).val < 2 := fun i => Classical.byContradiction (fun h =>
    hr i (all _ (by omega)))
  have two : k ≤ 2 := by
    apply Classical.byContradiction
    intro h
    have ne : ∀ i j, i ≠ j → (r i).val ≠ (r j).val := fun i j hij e =>
      hsep i j hij (Fin.ext e ▸ .refl (hr i))
    have a := small ⟨0, by omega⟩
    have b := small ⟨1, by omega⟩
    have c := small ⟨2, by omega⟩
    have d1 := ne ⟨0, by omega⟩ ⟨1, by omega⟩ (fun e => by have := Fin.mk.inj e; omega)
    have d2 := ne ⟨0, by omega⟩ ⟨2, by omega⟩ (fun e => by have := Fin.mk.inj e; omega)
    have d3 := ne ⟨1, by omega⟩ ⟨2, by omega⟩ (fun e => by have := Fin.mk.inj e; omega)
    omega
  simp only [List.length_cons, List.length_nil] at three
  omega

theorem K5e_outside : ∀ z : Fin 5, z ∉ [(2 : Fin 5), 3, 4] → z.val < 2 := by decide

theorem K5e_inside : ∀ z : Fin 5, z.val < 2 → z ∉ [(2 : Fin 5), 3, 4] := by decide

theorem K5e_attained : Attained K5e 3 2 := by
  have sep : ∀ a b, Reach K5e [2, 3, 4] a b → a = b := by
    intro a b h
    induction h with
    | refl => rfl
    | step h e hz _ =>
      have hy := (Local.live h).2
      exact absurd ⟨K5e_outside _ hy, K5e_outside _ hz⟩ e.2
  refine ⟨[2, 3, 4], by decide, 2, Nat.le_refl _,
    ⟨fun i => ⟨i.val, by omega⟩, fun i hi => ?_, fun i j hij h => ?_⟩, rfl⟩
  · exact K5e_inside _ i.isLt hi
  · have := Fin.mk.inj (sep _ _ h)
    exact hij (Fin.ext this)

/-- All hypotheses of `Removable`, together with attainment, hold for one graph. -/
theorem hypotheses_satisfiable : ∃ (n : Nat) (G : Rel n) (p q : Nat), Simple G ∧ Chordal G ∧
    Noncomplete G ∧ 0 < q ∧ q < p ∧ Tough G p q ∧ Attained G p q :=
  ⟨5, K5e, 3, 2, K5e_simple, K5e_chordal, K5e_noncomplete, by decide, by decide,
    K5e_tough, K5e_attained⟩

end ChordalTough
