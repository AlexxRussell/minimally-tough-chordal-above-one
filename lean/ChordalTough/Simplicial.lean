module
public import ChordalTough.Components

/-! Step 2a. A shortest path between two nonadjacent neighbours of a vertex, with interior
    outside its closed neighbourhood, closes to an induced cycle. Hence simplicial vertices. -/
@[expose] public section
namespace ChordalTough

variable {n : Nat} {G : Rel n}

/-- A walk of length m from a to b whose interior lies in C. -/
def Walk (G : Rel n) (C : VSet n) (a b : Fin n) (m : Nat) (f : Nat → Fin n) : Prop :=
  f 0 = a ∧ f m = b ∧ (∀ i, i < m → G (f i) (f (i+1))) ∧ ∀ i, 0 < i → i < m → C (f i)

theorem shortest {C : VSet n} {a b : Fin n} (h : ∃ m f, Walk G C a b m f) :
    ∃ m f, Walk G C a b m f ∧ ∀ m' f', Walk G C a b m' f' → m ≤ m' := by
  have : ∀ N m f, m ≤ N → Walk G C a b m f →
      ∃ m f, Walk G C a b m f ∧ ∀ m' f', Walk G C a b m' f' → m ≤ m' := by
    intro N
    induction N with
    | zero => exact fun m f hm hw => ⟨m, f, hw, fun _ _ _ => by omega⟩
    | succ N ih =>
      intro m f hm hw
      by_cases h : ∃ m' f', Walk G C a b m' f' ∧ m' < m
      · obtain ⟨m', f', hw', hl⟩ := h
        exact ih m' f' (by omega) hw'
      · exact ⟨m, f, hw, fun m' f' hw' => Nat.le_of_not_lt (fun hl => h ⟨m', f', hw', hl⟩)⟩
  obtain ⟨m, f, hw⟩ := h
  exact this m m f (Nat.le_refl _) hw

/-- Remove d steps after position i. -/
theorem shortcut {C : VSet n} {a b : Fin n} {m : Nat} {f : Nat → Fin n}
    (hw : Walk G C a b m f) (i d : Nat) (hd : i + d ≤ m)
    (he : i + d < m → G (f i) (f (i + d + 1)))
    (hend : i + d = m → f i = b) :
    Walk G C a b (m - d) (fun l => if l ≤ i then f l else f (l + d)) := by
  obtain ⟨h0, hm, hs, hC⟩ := hw
  refine ⟨by simpa using h0, ?_, ?_, ?_⟩
  · by_cases h : m - d ≤ i
    · have e : m - d = i := by omega
      simp only [e, Nat.le_refl, ite_true]
      exact hend (by omega)
    · simp only [h, ite_false]
      rw [show m - d + d = m by omega]
      exact hm
  · intro l hl
    by_cases h : l + 1 ≤ i
    · simp only [h, show l ≤ i by omega, ite_true]
      exact hs l (by omega)
    · by_cases h' : l ≤ i
      · have e : l = i := by omega
        subst e
        simp only [Nat.le_refl, ite_true, h, ite_false]
        rw [show l + 1 + d = l + d + 1 by omega]
        exact he (by omega)
      · simp only [h, h', ite_false]
        rw [show l + 1 + d = l + d + 1 by omega]
        exact hs (l + d) (by omega)
  · intro l h0 hl
    by_cases h : l ≤ i
    · simp only [h, ite_true]
      exact hC l h0 (by omega)
    · simp only [h, ite_false]
      exact hC (l + d) (by omega) (by omega)

theorem no_cycle (hs : Simple G) (hc : Chordal G) {C : VSet n} {v a b : Fin n}
    (ha : G v a) (hb : G v b) (hne : a ≠ b) (hna : ¬ G a b)
    (hC : ∀ c, C c → c ≠ v ∧ ¬ G v c) (path : ∃ m f, Walk G C a b m f) : False := by
  obtain ⟨m, f, hw, hmin⟩ := shortest path
  have hw' := hw
  obtain ⟨h0, hm, hst, hin⟩ := hw'
  have m2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · exact absurd (h0.symm.trans hm) hne
      · have := hst 0 (by omega)
        rw [h0] at this
        simp only [Nat.zero_add] at this
        rw [hm] at this
        exact absurd this hna
    · exact h
  -- chords and repetitions on the path are impossible
  have inj : ∀ i j, i < j → j ≤ m → f i ≠ f j := by
    intro i j hij hj e
    have := hmin _ _ (shortcut hw i (j - i) (by omega) (by
      intro h
      rw [show i + (j - i) = j by omega] at h ⊢
      rw [e]; exact hst j h) (by
      intro h
      rw [show i + (j - i) = j by omega] at h
      rw [e, h, hm]))
    omega
  have chord : ∀ i j, i + 1 < j → j ≤ m → ¬ G (f i) (f j) := by
    intro i j hij hj e
    have := hmin _ _ (shortcut hw i (j - i - 1) (by omega) (by
      intro h
      rw [show i + (j - i - 1) + 1 = j by omega]
      exact e) (by intro h; omega))
    omega
  have fv : ∀ i, i ≤ m → f i ≠ v := by
    intro i hi e
    by_cases h1 : i = 0
    · subst h1; rw [h0] at e; subst e; exact hs.1 _ ha
    · by_cases h2 : i = m
      · subst h2; rw [hm] at e; subst e; exact hs.1 _ hb
      · exact (hC _ (hin i (by omega) (by omega))).1 e
  have vadj : ∀ i, i ≤ m → (G v (f i) ↔ i = 0 ∨ i = m) := by
    intro i hi
    constructor
    · intro e
      apply Classical.byContradiction
      intro h
      exact (hC _ (hin i (by omega) (by omega))).2 e
    · rintro (rfl | rfl)
      · rw [h0]; exact ha
      · rw [hm]; exact hb
  have fadj : ∀ i j, i ≤ m → j ≤ m → (G (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    constructor
    · intro e
      rcases Nat.lt_trichotomy i j with h | h | h
      · apply Classical.byContradiction
        intro h'
        exact chord i j (by omega) hj e
      · subst h; exact absurd e (hs.1 _)
      · apply Classical.byContradiction
        intro h'
        exact chord j i (by omega) hi (hs.2 _ _ e)
    · rintro (rfl | rfl)
      · exact hst i (by omega)
      · exact hs.2 _ _ (hst j (by omega))
  have cons : ∀ i j, i < m + 2 → ((i + 1) % (m + 2) = j ↔
      (i ≤ m ∧ i + 1 = j) ∨ (i = m + 1 ∧ j = 0)) := by
    intro i j hi
    by_cases h : i = m + 1
    · subst h
      rw [show m + 1 + 1 = m + 2 by omega, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  apply hc
  refine ⟨m + 2, by omega, fun i => if i.val ≤ m then f i.val else v, ?_, ?_⟩
  · intro i j e
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val ≤ m <;> by_cases h2 : j.val ≤ m <;>
      simp only [h1, h2, ite_true, ite_false] at e
    · rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact absurd e (inj _ _ h h2)
      · exact h
      · exact absurd e.symm (inj _ _ h h1)
    · exact absurd e (fv _ h1)
    · exact absurd e.symm (fv _ h2)
    · omega
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    unfold Consecutive
    rw [cons _ _ hi, cons _ _ hj]
    show G (if i.val ≤ m then f i.val else v) (if j.val ≤ m then f j.val else v) ↔ _
    by_cases h1 : i.val ≤ m <;> by_cases h2 : j.val ≤ m
    · rw [ite_eq_left h1, ite_eq_left h2, fadj _ _ h1 h2]; omega
    · rw [ite_eq_left h1, ite_eq_right h2]
      have : G (f i.val) v ↔ G v (f i.val) := ⟨hs.2 _ _, hs.2 _ _⟩
      rw [this, vadj _ h1]; omega
    · rw [ite_eq_right h1, ite_eq_left h2, vadj _ h2]; omega
    · rw [ite_eq_right h1, ite_eq_right h2]
      constructor
      · intro e; exact absurd e (hs.1 _)
      · omega

/-- Walks through a connected set. -/
theorem walk_of_conn {C : VSet n} {a c d : Fin n} (hac : G a c) (h : Conn G C c d) :
    ∃ (m : Nat) (f : Nat → Fin n), 0 < m ∧ f 0 = a ∧ f m = d ∧ (∀ i, i < m → G (f i) (f (i+1))) ∧
      ∀ i, 0 < i → i ≤ m → C (f i) := by
  induction h with
  | refl hu =>
    refine ⟨1, fun i => if i = 0 then a else c, by omega, by simp, by simp, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hac
    · intro i h0 _
      simpa [show i ≠ 0 by omega] using hu
  | step _ he hw ih =>
    rename_i v w _
    obtain ⟨m, f, hm, h0, h1, h2, h3⟩ := ih
    refine ⟨m + 1, fun i => if i ≤ m then f i else w, by omega, by simpa using h0,
      by simp [show ¬ (m + 1 ≤ m) by omega], ?_, ?_⟩
    · intro i hi
      by_cases h : i < m
      · simpa [show i ≤ m by omega, show i + 1 ≤ m by omega] using h2 i h
      · have : i = m := by omega
        subst this
        simpa [h1, show ¬ (i + 1 ≤ i) by omega] using he
    · intro i h0 hi
      by_cases h : i ≤ m
      · simpa [h] using h3 i h0 h
      · simpa [h] using hw

/-- w is simplicial in the graph induced on S. -/
def Simp (G : Rel n) (S : VSet n) (w : Fin n) : Prop :=
  S w ∧ ∀ u v, S u → S v → G w u → G w v → u ≠ v → G u v

theorem simplicial_away (hs : Simple G) (hc : Chordal G) : ∀ (m : Nat) (S : VSet n),
    card S ≤ m → ∀ v u, S v → S u → v ≠ u → ¬ G v u →
    ∃ w, Simp G S w ∧ w ≠ v ∧ ¬ G v w := by
  intro m
  induction m with
  | zero =>
    intro S hS v u hv
    have := card_pos hv
    omega
  | succ m ih =>
    intro S hS v u hv hu hne hna
    let U : VSet n := fun w => S w ∧ w ≠ v ∧ ¬ G v w
    let C : VSet n := fun w => Conn G U u w
    let N : VSet n := fun s => S s ∧ ¬ C s ∧ ∃ c, C c ∧ G s c
    let S' : VSet n := fun w => C w ∨ N w
    have hCU : ∀ c, C c → U c := fun c h => h.live.2
    have uC : C u := .refl ⟨hu, hne.symm, hna⟩
    have hvN : ¬ N v := fun ⟨_, _, c, hc, e⟩ => (hCU c hc).2.2 e
    have hNv : ∀ s, N s → G v s := by
      intro s hN
      have hN' := hN
      obtain ⟨hS, hnC, c, hc, e⟩ := hN'
      apply Classical.byContradiction
      intro h
      exact hnC (Conn.step hc (hs.2 _ _ e) ⟨hS, fun e => hvN (e ▸ hN), h⟩)
    have sub : ∀ w, S' w → S w := by
      rintro w (h | h)
      · exact (hCU w h).1
      · exact h.1
    have hv' : ¬ S' v := by
      rintro (h | h)
      · exact (hCU v h).2.1 rfl
      · exact hvN h
    have small := card_lt sub hv hv'
    have Ncl : ∀ a b, N a → N b → a ≠ b → G a b := by
      intro a b ha hb hab
      apply Classical.byContradiction
      intro nab
      refine no_cycle hs hc (C := C) (hNv a ha) (hNv b hb) hab nab
        (fun c h => (hCU c h).2) ?_
      obtain ⟨_, _, c, hcC, e⟩ := ha
      obtain ⟨_, _, d, hdC, e'⟩ := hb
      have cd : Conn G U c d := (Conn.symm hs hcC).trans hdC
      have cd' : Conn G C c d := (Conn.lift (A := C) (B := C) hcC
        (fun a b ha _ hb e => ⟨.step ha e hb, .step ha e hb, e⟩) hcC cd).2
      obtain ⟨m, f, hm, h0, h1, h2, h3⟩ := walk_of_conn e cd'
      refine ⟨m + 1, fun i => if i ≤ m then f i else b, by simpa using h0,
        by simp [show ¬ (m + 1 ≤ m) by omega], ?_, ?_⟩
      · intro i hi
        by_cases h : i < m
        · simpa [show i ≤ m by omega, show i + 1 ≤ m by omega] using h2 i h
        · have : i = m := by omega
          subst this
          simpa [h1, show ¬ (i + 1 ≤ i) by omega] using hs.2 _ _ e'
      · intro i h0 hi
        simpa [show i ≤ m by omega] using h3 i h0 (by omega)
    have key : ∃ w, C w ∧ Simp G S' w := by
      by_cases h1 : ∃ s b, N s ∧ S' b ∧ s ≠ b ∧ ¬ G s b
      · obtain ⟨s, b, hsN, hb, hsb, hnsb⟩ := h1
        obtain ⟨w, hw, hws, hnw⟩ := ih S' (by omega) s b (.inr hsN) hb hsb hnsb
        rcases hw.1 with h | h
        · exact ⟨w, h, hw⟩
        · exact absurd (Ncl s w hsN h hws.symm) hnw
      · by_cases h2 : ∃ c b, S' c ∧ S' b ∧ c ≠ b ∧ ¬ G c b
        · obtain ⟨c, b, hc, hb, hcb, hncb⟩ := h2
          obtain ⟨w, hw, hwc, hnw⟩ := ih S' (by omega) c b hc hb hcb hncb
          rcases hw.1 with h | h
          · exact ⟨w, h, hw⟩
          · exact absurd ⟨w, c, h, hc, hwc, fun e => hnw (hs.2 _ _ e)⟩ h1
        · refine ⟨u, uC, .inl uC, fun a b ha hb _ _ hab => ?_⟩
          exact Classical.byContradiction (fun h => h2 ⟨a, b, ha, hb, hab, h⟩)
    obtain ⟨w, hwC, hw⟩ := key
    have nb : ∀ a, S a → G w a → S' a := by
      intro a ha e
      by_cases h : C a
      · exact .inl h
      · exact .inr ⟨ha, h, w, hwC, hs.2 _ _ e⟩
    exact ⟨w, ⟨sub w hw.1, fun a b ha hb ea eb hab =>
      hw.2 a b (nb a ha ea) (nb b hb eb) ea eb hab⟩, (hCU w hwC).2⟩

theorem exists_simplicial (hs : Simple G) (hc : Chordal G) {S : VSet n}
    (h : ∃ v, S v) : ∃ w, Simp G S w := by
  by_cases h2 : ∃ a b, S a ∧ S b ∧ a ≠ b ∧ ¬ G a b
  · obtain ⟨a, b, ha, hb, hab, hn⟩ := h2
    obtain ⟨w, hw, _⟩ := simplicial_away hs hc _ S (Nat.le_refl _) a b ha hb hab hn
    exact ⟨w, hw⟩
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, hv, fun a b ha hb _ _ hab =>
      Classical.byContradiction (fun h => h2 ⟨a, b, ha, hb, hab, h⟩)⟩

end ChordalTough
