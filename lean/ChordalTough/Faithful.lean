module
public import ChordalTough.Main

/-! Faithfulness. (1) The nodes of a `Tree` are exactly the maximal cliques. (2) Every finite
    noncomplete graph attains a rational toughness. (3) The conjecture over any linearly ordered
    field, with toughness defined as in `Mathoverflow210811.IsMinimallyTough` of the
    formal-conjectures repository: G is t-tough, not t'-tough for any t' > t, and no G - e is
    t-tough. The real numbers are such a field, and no completeness property is needed. -/
@[expose] public section
namespace ChordalTough

variable {n : Nat} {G : Rel n} {p q : Nat}

/-! ### Rooted clique trees -/
namespace Tree

variable {T : Tree G (All n)} {a b : Fin n}

/-- A bag contained in another bag belongs to the same node. -/
theorem bag_injective (ha : T.node a) (hb : T.node b) (h : ∀ v, T.Q a v → T.Q b v) : a = b := by
  apply Classical.byContradiction
  intro hab
  by_cases e : T.Up b a
  · rcases e.last with e' | ⟨c, hc, hbc⟩
    · exact hab e'.symm
    · obtain ⟨v, h1, h2⟩ := T.up_ne c hc.1 hc.2.1
      rw [hc.2.2] at h1
      exact h2 (cross (h v h1) hbc (fun hcv => hc.not_up ((up_top h1).trans hcv)))
  · have hr : a ≠ T.root := fun h => e (h ▸ up_root hb)
    obtain ⟨v, h1, h2⟩ := T.down_ne a ha hr
    exact h2 (conf_or h1 (fun hc => e ((up_top (h v h1)).trans hc))).2

/-- Every bag is a maximal clique. -/
theorem bag_maximal (ha : T.node a) {K : VSet n} (hK : ∀ u v, K u → K v → u ≠ v → G u v)
    (h : ∀ v, T.Q a v → K v) : ∀ v, K v → T.Q a v := by
  obtain ⟨b, hb, hKb⟩ := T.helly K (fun _ _ => trivial) hK
  have := bag_injective ha hb (fun v hv => hKb v (h v hv))
  exact this ▸ hKb

/-- Every maximal clique is a bag. -/
theorem maximal_bag {K : VSet n} (hK : ∀ u v, K u → K v → u ≠ v → G u v)
    (hmax : ∀ K' : VSet n, (∀ u v, K' u → K' v → u ≠ v → G u v) → (∀ v, K v → K' v) →
      ∀ v, K' v → K v) : ∃ a, T.node a ∧ ∀ v, K v ↔ T.Q a v := by
  obtain ⟨b, hb, hKb⟩ := T.helly K (fun _ _ => trivial) hK
  exact ⟨b, hb, fun v => ⟨hKb v, hmax _ (T.clique b) hKb v⟩⟩

end Tree

/-! ### Rational toughness -/

/-- No chordal noncomplete graph is minimally tough at any rational threshold above one. -/
theorem not_minimallyTough (hs : Simple G) (hc : Chordal G) (_hn : Noncomplete G)
    (hq : 0 < q) (hpq : q < p) : ¬ MinimallyTough G p q :=
  no_minimally_tough_chordal_above_one n G hs hc p q hq hpq

theorem reach_of_delete {X : List (Fin n)} {x y u v : Fin n}
    (h : Reach (deleteEdge G x y) X u v) : Reach G X u v := by
  induction h with
  | refl h => exact .refl h
  | step _ e h ih => exact .step ih e.1 h

/-- Some edge deletion leaves the toughness exactly unchanged. -/
theorem toughness_preserved (hs : Simple G) (hc : Chordal G) (hn : Noncomplete G)
    (hq : 0 < q) (hpq : q < p) (ht : Tough G p q) (ha : Attained G p q) :
    ∃ x y, G x y ∧ Tough (deleteEdge G x y) p q ∧ Attained (deleteEdge G x y) p q := by
  obtain ⟨x, y, e, h⟩ := removable_leaf_separator_edge n G hs hc hn p q hq hpq ht
  obtain ⟨X, nd, k, hk, ⟨r, hr, hsep⟩, heq⟩ := ha
  exact ⟨x, y, e, h, X, nd, k, hk,
    ⟨r, hr, fun i j hij hR => hsep i j hij (reach_of_delete hR)⟩, heq⟩

/-- Among finitely many denominators a least ratio exists. -/
theorem best (N : Nat) : ∀ P : Nat → Nat → Prop, (∀ m k, P m k → 1 ≤ k ∧ k ≤ N) →
    (∃ m k, P m k) → ∃ m k, P m k ∧ ∀ m' k', P m' k' → m * k' ≤ m' * k := by
  induction N with
  | zero =>
    rintro P hP ⟨m, k, h⟩
    have := hP m k h
    omega
  | succ N ih =>
    intro P hP hex
    have least : ∀ B m, m ≤ B → P m (N+1) → ∃ m, P m (N+1) ∧ ∀ m', P m' (N+1) → m ≤ m' := by
      intro B
      induction B with
      | zero => exact fun m hm h => ⟨m, h, fun _ _ => by omega⟩
      | succ B ihB =>
        intro m hm h
        by_cases h' : ∃ m', P m' (N+1) ∧ m' < m
        · obtain ⟨m', h1, h2⟩ := h'
          exact ihB m' (by omega) h1
        · exact ⟨m, h, fun m' h1 => Nat.le_of_not_lt (fun h2 => h' ⟨m', h1, h2⟩)⟩
    by_cases hs : ∃ m k, P m k ∧ k ≤ N
    · obtain ⟨m₂, k₂, ⟨h2, hk2⟩, hmin⟩ := ih (fun m k => P m k ∧ k ≤ N)
        (fun m k h => ⟨(hP m k h.1).1, h.2⟩) hs
      by_cases ht : ∃ m, P m (N+1)
      · obtain ⟨m, hm⟩ := ht
        obtain ⟨m₁, h1, h1min⟩ := least m m (Nat.le_refl _) hm
        by_cases hle : m₁ * k₂ ≤ m₂ * (N+1)
        · refine ⟨m₁, N+1, h1, fun m' k' h => ?_⟩
          have hk := hP m' k' h
          by_cases hk' : k' ≤ N
          · have a1 := hmin m' k' ⟨h, hk'⟩
            have a2 := Nat.mul_le_mul_right k' hle
            have a3 := Nat.mul_le_mul_right (N+1) a1
            have pos := (hP m₂ k₂ h2).1
            refine Nat.le_of_mul_le_mul_right (c := k₂) ?_ pos
            calc m₁ * k' * k₂ = m₁ * k₂ * k' := Nat.mul_right_comm _ _ _
              _ ≤ m₂ * (N+1) * k' := a2
              _ = m₂ * k' * (N+1) := Nat.mul_right_comm _ _ _
              _ ≤ m' * k₂ * (N+1) := a3
              _ = m' * (N+1) * k₂ := Nat.mul_right_comm _ _ _
          · have e : k' = N+1 := by omega
            subst e
            exact Nat.mul_le_mul_right _ (h1min m' h)
        · refine ⟨m₂, k₂, h2, fun m' k' h => ?_⟩
          have hk := hP m' k' h
          by_cases hk' : k' ≤ N
          · exact hmin m' k' ⟨h, hk'⟩
          · have e : k' = N+1 := by omega
            subst e
            have := Nat.mul_le_mul_right k₂ (h1min m' h)
            omega
      · refine ⟨m₂, k₂, h2, fun m' k' h => hmin m' k' ⟨h, ?_⟩⟩
        have hk := hP m' k' h
        apply Classical.byContradiction
        intro hk'
        exact ht ⟨m', (show k' = N+1 by omega) ▸ h⟩
    · obtain ⟨m, k, h⟩ := hex
      have top : ∀ m k, P m k → k = N+1 := by
        intro m k h
        have hk := hP m k h
        apply Classical.byContradiction
        intro hk'
        exact hs ⟨m, k, h, by omega⟩
      have e := top m k h
      subst e
      obtain ⟨m₁, h1, h1min⟩ := least m m (Nat.le_refl _) h
      refine ⟨m₁, N+1, h1, fun m' k' h => ?_⟩
      have e := top m' k' h
      subst e
      exact Nat.mul_le_mul_right _ (h1min m' h)

theorem atLeast_le {X : List (Fin n)} {k : Nat} (h : AtLeast G X k) : k ≤ n := by
  obtain ⟨r, hr, hsep⟩ := h
  have h1 := card_inj (S := fun _ => True) r (fun i j e => Classical.byContradiction (fun h =>
    hsep i j h (e ▸ .refl (hr i)))) (fun _ => trivial)
  have h2 := card_compl (n := n) (fun _ => True)
  omega

theorem atLeast_two (hs : Simple G) {v w : Fin n} (hvw : v ≠ w) (h : ¬ G v w) :
    ∃ X : List (Fin n), X.Nodup ∧ AtLeast G X 2 := by
  obtain ⟨X, nd, _, mem⟩ := exists_list (fun u => u ≠ v ∧ u ≠ w)
  have sep : ∀ a b, Reach G X a b → a = b := by
    intro a b hR
    induction hR with
    | refl => rfl
    | step b e hz ih =>
      rename_i y z
      have hy := (Local.live b).2
      have cy : y = v ∨ y = w := Classical.byContradiction (fun h' =>
        hy ((mem y).mpr ⟨fun e => h' (.inl e), fun e => h' (.inr e)⟩))
      have cz : z = v ∨ z = w := Classical.byContradiction (fun h' =>
        hz ((mem z).mpr ⟨fun e => h' (.inl e), fun e => h' (.inr e)⟩))
      rcases cy with rfl | rfl <;> rcases cz with rfl | rfl
      · exact absurd e (hs.1 _)
      · exact absurd e h
      · exact absurd (hs.2 _ _ e) h
      · exact absurd e (hs.1 _)
  refine ⟨X, nd, fun i => if i.val = 0 then v else w, fun i hi => ?_, fun i j hij hR => ?_⟩
  · have := (mem _).mp hi
    by_cases h0 : i.val = 0
    · simp [h0] at this
    · simp [h0] at this
  · have e := sep _ _ hR
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : i.val = 0 <;> by_cases h1 : j.val = 0
    · exact hij (Fin.ext (h0.trans h1.symm))
    · simp [h0, h1] at e; exact hvw e
    · simp [h0, h1] at e; exact hvw e.symm
    · exact hij (Fin.ext (by omega))

/-- Every finite noncomplete graph has a rational toughness, attained by a cut. -/
theorem ratio_attained (hs : Simple G) (hn : Noncomplete G) :
    ∃ p q, 2 ≤ q ∧ Tough G p q ∧ Attained G p q ∧
      ∃ X : List (Fin n), X.Nodup ∧ X.length = p ∧ AtLeast G X q := by
  obtain ⟨v, w, hvw, h⟩ := hn
  obtain ⟨X₀, nd₀, h₀⟩ := atLeast_two hs hvw h
  obtain ⟨m, k, ⟨X, nd, hl, hk, hA⟩, hmin⟩ := best n
    (fun m k => ∃ X : List (Fin n), X.Nodup ∧ X.length = m ∧ 2 ≤ k ∧ AtLeast G X k)
    (by rintro m k ⟨X, _, _, h2, hA⟩; exact ⟨by omega, atLeast_le hA⟩)
    ⟨_, 2, X₀, nd₀, rfl, Nat.le_refl _, h₀⟩
  refine ⟨m, k, hk, ?_, ⟨X, nd, k, hk, hA, by rw [hl, Nat.mul_comm]⟩, X, nd, hl, hA⟩
  intro Y ndY j hj hY
  have := hmin Y.length j ⟨Y, ndY, rfl, hj, hY⟩
  rwa [Nat.mul_comm k]

/-! ### Thresholds in a linearly ordered field, such as the real numbers -/

theorem atLeast_mono {X : List (Fin n)} {j k : Nat} (h : AtLeast G X k) (hjk : j ≤ k) :
    AtLeast G X j := by
  obtain ⟨r, hr, hsep⟩ := h
  refine ⟨fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hjk⟩, fun i => hr _, fun i j hij => ?_⟩
  exact hsep _ _ (fun e => hij (Fin.ext (Fin.mk.inj e)))

/-- G - X has exactly k components. -/
def Comps (G : Rel n) (X : List (Fin n)) (k : Nat) : Prop :=
  AtLeast G X k ∧ ¬ AtLeast G X (k + 1)

theorem exists_comps {X : List (Fin n)} {k : Nat} (h : AtLeast G X k) :
    ∃ j, k ≤ j ∧ Comps G X j := by
  have : ∀ d k, n ≤ k + d → AtLeast G X k → ∃ j, k ≤ j ∧ Comps G X j := by
    intro d
    induction d with
    | zero =>
      exact fun k hd h => ⟨k, Nat.le_refl _, h, fun h' => by have := atLeast_le h'; omega⟩
    | succ d ih =>
      intro k hd h
      by_cases h' : AtLeast G X (k+1)
      · obtain ⟨j, hj, hc⟩ := ih (k+1) (by omega) h'
        exact ⟨j, by omega, hc⟩
      · exact ⟨k, Nat.le_refl _, h, h'⟩
  exact this n k (by omega) h

section Field
open Lean.Grind Std

attribute [local instance] Semiring.natCast

universe u
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- `t * c(G - X) ≤ |X|` whenever `c(G - X) > 1`. -/
def IsTough (G : Rel n) (t : K) : Prop :=
  ∀ X : List (Fin n), X.Nodup → ∀ k : Nat, Comps G X k → 1 < k →
    t * (k : K) ≤ (X.length : K)

/-- The toughness of G is t. -/
def HasToughness (G : Rel n) (t : K) : Prop :=
  IsTough G t ∧ ∀ t', t < t' → ¬ IsTough G t'

/-- The toughness of G is t and deleting any edge decreases it. -/
def IsMinimallyTough (G : Rel n) (t : K) : Prop :=
  HasToughness G t ∧ ∀ x y, G x y → ¬ IsTough (deleteEdge G x y) t

theorem scale_iff {t : K} {p q : Nat} (hq : 0 < q) (h : t * (q : K) = (p : K)) (k m : Nat) :
    t * (k : K) ≤ (m : K) ↔ p * k ≤ q * m := by
  have hq' : (0 : K) < (q : K) := OrderedRing.pos_natCast_of_pos q hq
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hq']
  have e1 : t * (k : K) * (q : K) = ((p * k : Nat) : K) := by
    rw [Semiring.natCast_mul, ← h]
    grind
  have e2 : (m : K) * (q : K) = ((q * m : Nat) : K) := by
    rw [Semiring.natCast_mul]
    grind
  rw [e1, e2]
  exact ⟨OrderedRing.le_of_natCast_le_natCast _ _, OrderedRing.natCast_le_natCast_of_le _ _⟩

/-- At a rational parameter the field version is the integer version. -/
theorem isTough_iff {t : K} {p q : Nat} (hq : 0 < q) (h : t * (q : K) = (p : K)) :
    IsTough G t ↔ Tough G p q := by
  constructor
  · intro ht X nd k hk hA
    obtain ⟨j, hj, hc⟩ := exists_comps hA
    have := (scale_iff hq h j X.length).mp (ht X nd j hc (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left p hj) this
  · intro ht X nd k hc hk
    exact (scale_iff hq h k X.length).mpr (ht X nd k hk hc.1)

/-- A graph with a toughness in K is noncomplete. -/
theorem noncomplete_of_hasToughness {t : K} (h : HasToughness G t) : Noncomplete G := by
  apply Classical.byContradiction
  intro hn
  apply h.2 (t + 1) (by have := OrderedRing.zero_lt_one (R := K); grind)
  intro X _ k hc hk
  obtain ⟨r, hr, hsep⟩ := atLeast_mono hc.1 (show 2 ≤ k from hk)
  exfalso
  refine hsep 0 1 (by simp) ?_
  by_cases e : r 0 = r 1
  · exact e ▸ .refl (hr 0)
  · exact .step (.refl (hr 0)) (Classical.byContradiction (fun h' => hn ⟨_, _, e, h'⟩)) (hr 1)

/-- A toughness in K is a rational number attained by a cut. -/
theorem hasToughness_rational (hs : Simple G) {t : K} (h : HasToughness G t) :
    ∃ p q : Nat, 0 < q ∧ t * (q : K) = (p : K) ∧ Tough G p q ∧ Attained G p q := by
  obtain ⟨p, q, hq, ht, ha, X, nd, hl, hA⟩ :=
    ratio_attained hs (noncomplete_of_hasToughness h)
  have hq0 : 0 < q := by omega
  have hq' : (0 : K) < (q : K) := OrderedRing.pos_natCast_of_pos q hq0
  refine ⟨p, q, hq0, ?_, ht, ha⟩
  -- the rational value s = p/q
  have hs' : ((p : K) * (q : K)⁻¹) * (q : K) = (p : K) := by
    have : (q : K) ≠ 0 := by intro e; rw [e] at hq'; exact absurd hq' (by grind)
    grind
  have tough_s : IsTough G ((p : K) * (q : K)⁻¹) := (isTough_iff hq0 hs').mpr ht
  have h1 : ¬ t < (p : K) * (q : K)⁻¹ := fun hl => h.2 _ hl tough_s
  have h2 : ¬ (p : K) * (q : K)⁻¹ < t := by
    intro hl'
    obtain ⟨j, hj, hc⟩ := exists_comps hA
    have b1 := h.1 X nd j hc (by omega)
    have hj' : (0 : K) < (j : K) := OrderedRing.pos_natCast_of_pos j (by omega)
    have b2 := OrderedRing.mul_lt_mul_of_pos_right hl' hj'
    have b3 : (p : K) * (q : K)⁻¹ * (j : K) < (X.length : K) := by grind
    have b4 := (scale_iff hq0 hs' j X.length)
    have b5 : ¬ (X.length : K) ≤ (p : K) * (q : K)⁻¹ * (j : K) := by grind
    apply b5
    have b6 : (p : K) * (q : K)⁻¹ * (q : K) ≤ (p : K) * (q : K)⁻¹ * (j : K) := by
      apply OrderedRing.mul_le_mul_of_nonneg_left
      · exact OrderedRing.natCast_le_natCast_of_le _ _ hj
      · have := OrderedRing.natCast_nonneg (R := K) (a := p)
        have := (Field.IsOrdered.inv_pos_iff (a := (q : K))).mpr hq'
        exact OrderedRing.mul_nonneg (by assumption) (by grind)
    rw [hs'] at b6
    rw [hl]
    exact b6
  have : t = (p : K) * (q : K)⁻¹ := by grind
  rw [this]
  exact hs'

/-- The conjecture for thresholds in any linearly ordered field. For the real numbers this is
    the formal-conjectures statement on the vertex type `Fin n`. -/
theorem no_minimally_tough_chordal_field (hs : Simple G) (hc : Chordal G) (t : K) (ht : 1 < t) :
    ¬ IsMinimallyTough G t := by
  intro hm
  obtain ⟨p, q, hq, e, hT, _⟩ := hasToughness_rational hs hm.1
  have hpq : q < p := by
    apply OrderedRing.lt_of_natCast_lt_natCast (R := K)
    rw [← e]
    have := OrderedRing.mul_lt_mul_of_pos_right ht (OrderedRing.pos_natCast_of_pos (R := K) q hq)
    grind
  obtain ⟨x, y, hxy, keep⟩ := removable_leaf_separator_edge n G hs hc
    (noncomplete_of_hasToughness hm.1) p q hq hpq hT
  exact hm.2 x y hxy ((isTough_iff hq e).mpr keep)

end Field
end ChordalTough
