module
public import ChordalTough.Defs

/-! Step 1. Finite sums, cardinalities, component counts and the scaled score.
    Vertex sets are predicates on `Fin n`. A component is counted by its least vertex. -/
@[expose] public section
namespace ChordalTough
open Counting

variable {n : Nat}

abbrev VSet (n : Nat) := Fin n → Prop

open Classical in
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_pos hp, ind_pos (h hp)]; exact Nat.le_refl _
  · rw [ind_neg hp]; exact Nat.zero_le _
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

theorem total_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  Nat.le_antisymm (total_mono xs f g (fun x hx => Nat.le_of_eq (h x hx)))
    (total_mono xs g f (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem total_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    total (a :: l) f = f a + total l f := by simp [total]

theorem total_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem total_mem_le {α : Type} (xs : List α) (f : α → Nat) {a : α} (h : a ∈ xs) :
    f a ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons b l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem total_single {α : Type} (xs : List α) (hn : xs.Nodup) (F : α → Nat) {a : α}
    (h : a ∈ xs) : total xs (fun b => ind (b = a) * F b) = F a := by
  induction xs with
  | nil => simp at h
  | cons b l ih =>
    rw [total_cons]
    have hn' := List.nodup_cons.mp hn
    by_cases e : b = a
    · subst e
      rw [ind_pos rfl, total_zero l]
      · omega
      · intro x hx
        rw [ind_neg (fun e : x = b => hn'.1 (by rw [← e]; exact hx))]; omega
    · rw [ind_neg e]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl e
      · rw [ih hn'.2 h]; omega

open Classical in
theorem total_filter {α : Type} (xs : List α) (P : α → Prop) (F : α → Nat) :
    total (xs.filter (fun a => decide (P a))) F = total xs (fun a => ind (P a) * F a) := by
  induction xs with
  | nil => rfl
  | cons b l ih =>
    rw [total_cons]
    by_cases e : P b
    · rw [List.filter_cons_of_pos (by simpa using e), total_cons, ih, ind_pos e]; omega
    · rw [List.filter_cons_of_neg (by simpa using e), ih, ind_neg e]; omega

/-- Sum over all labels. -/
noncomputable def sum (f : Fin n → Nat) : Nat := total (List.finRange n) f

theorem sum_add (f g : Fin n → Nat) : sum (fun x => f x + g x) = sum f + sum g :=
  total_add _ f g
theorem sum_mono (f g : Fin n → Nat) (h : ∀ x, f x ≤ g x) : sum f ≤ sum g :=
  total_mono _ f g (fun x _ => h x)
theorem sum_congr (f g : Fin n → Nat) (h : ∀ x, f x = g x) : sum f = sum g :=
  total_congr _ f g (fun x _ => h x)
theorem sum_single (F : Fin n → Nat) (a : Fin n) :
    sum (fun b => ind (b = a) * F b) = F a :=
  total_single _ (List.nodup_finRange n) F (List.mem_finRange a)
theorem le_sum (f : Fin n → Nat) (a : Fin n) : f a ≤ sum f :=
  total_mem_le _ f (List.mem_finRange a)
theorem sum_swap (f : Fin n → Fin n → Nat) :
    sum (fun x => sum (f x)) = sum (fun y => sum (fun x => f x y)) :=
  swap _ _ f

noncomputable def card (S : VSet n) : Nat := sum (fun v => ind (S v))

theorem card_mono {S T : VSet n} (h : ∀ v, S v → T v) : card S ≤ card T :=
  sum_mono _ _ (fun v => ind_mono (h v))

theorem card_union_le {S A B : VSet n} (h : ∀ v, S v → A v ∨ B v) :
    card S ≤ card A + card B := by
  unfold card
  rw [← sum_add]
  apply sum_mono
  intro v
  by_cases hs : S v
  · rw [ind_pos hs]
    rcases h v hs with a | b
    · rw [ind_pos a]; omega
    · rw [ind_pos b]; omega
  · rw [ind_neg hs]; omega

theorem card_disjoint {S A B : VSet n} (ha : ∀ v, A v → S v) (hb : ∀ v, B v → S v)
    (hd : ∀ v, A v → ¬ B v) : card A + card B ≤ card S := by
  unfold card
  rw [← sum_add]
  apply sum_mono
  intro v
  by_cases a : A v
  · rw [ind_pos a, ind_neg (hd v a), ind_pos (ha v a)]; omega
  · rw [ind_neg a]
    have := ind_mono (hb v)
    omega

open Classical in
theorem card_filter (S : VSet n) :
    ((List.finRange n).filter (fun v => decide (S v))).length = card S := by
  have h : ∀ l : List (Fin n), (l.filter (fun v => decide (S v))).length
      = total l (fun v => ind (S v)) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [total_cons]
      by_cases e : S b
      · rw [List.filter_cons_of_pos (by simpa using e), List.length_cons, ih, ind_pos e]; omega
      · rw [List.filter_cons_of_neg (by simpa using e), ih, ind_neg e]; omega
  exact h _

theorem exists_list (S : VSet n) :
    ∃ L : List (Fin n), L.Nodup ∧ L.length = card S ∧ ∀ v, v ∈ L ↔ S v := by
  classical
  refine ⟨_, (List.nodup_finRange n).filter _, card_filter S, fun v => ?_⟩
  simp

theorem card_inj {k : Nat} {S : VSet n} (r : Fin k → Fin n)
    (hr : ∀ i j, r i = r j → i = j) (hS : ∀ i, S (r i)) : k ≤ card S := by
  classical
  rw [← card_filter]
  have nd : ((List.finRange k).map r).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange k).imp (fun h e => h (hr _ _ e))
  have := List.Nodup.length_le_of_subset nd
    (l₂ := (List.finRange n).filter (fun v => decide (S v))) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hS i⟩)
  simpa using this

theorem card_single (a : Fin n) : card (fun v => v = a) = 1 := by
  have := sum_single (fun _ => 1) a
  simpa [card] using this

theorem card_pos {S : VSet n} {a : Fin n} (h : S a) : 1 ≤ card S := by
  rw [← card_single a]
  exact card_mono (fun v e => e ▸ h)

theorem card_two {S : VSet n} {a b : Fin n} (ha : S a) (hb : S b) (h : a ≠ b) :
    2 ≤ card S := by
  have := card_disjoint (S := S) (A := fun v => v = a) (B := fun v => v = b)
    (fun v e => e ▸ ha) (fun v e => e ▸ hb) (fun v e e' => h (e.symm.trans e'))
  rw [card_single, card_single] at this
  exact this

theorem card_lt {S T : VSet n} (h : ∀ v, S v → T v) {a : Fin n} (ha : T a) (hn : ¬ S a) :
    card S + 1 ≤ card T := by
  have := card_disjoint (S := T) (A := S) (B := fun v => v = a) h
    (fun v e => e ▸ ha) (fun v s e => hn (e ▸ s))
  rwa [card_single] at this

theorem exists_ne_of_card {S : VSet n} (h : 2 ≤ card S) (a : Fin n) : ∃ b, S b ∧ b ≠ a := by
  apply Classical.byContradiction
  intro no
  have : card S ≤ card (fun v => v = a) := card_mono (fun v hv =>
    Classical.byContradiction (fun e => no ⟨v, hv, e⟩))
  rw [card_single] at this
  omega

theorem card_empty {S : VSet n} (h : ∀ v, ¬ S v) : card S = 0 :=
  total_zero _ _ (fun v _ => ind_neg (h v))

theorem card_compl (S : VSet n) : card S + card (fun v => ¬ S v) = n := by
  unfold card
  rw [← sum_add, sum_congr _ (fun _ => 1)]
  · have : ∀ l : List (Fin n), total l (fun _ => 1) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => rw [total_cons, ih, List.length_cons]; omega
    unfold sum
    rw [this, List.length_finRange]
  · intro v
    by_cases h : S v
    · rw [ind_pos h, ind_neg (not_not_intro h)]
    · rw [ind_neg h, ind_pos h]

theorem exists_min (P : VSet n) (r : Fin n → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → r a ≤ r b := by
  have : ∀ m a, P a → r a ≤ m → ∃ a, P a ∧ ∀ b, P b → r a ≤ r b := by
    intro m
    induction m with
    | zero => exact fun a ha hm => ⟨a, ha, fun b _ => by omega⟩
    | succ m ih =>
      intro a ha hm
      by_cases h : ∃ b, P b ∧ r b < r a
      · obtain ⟨b, hb, hlt⟩ := h
        exact ih b hb (by omega)
      · exact ⟨a, ha, fun b hb => Nat.le_of_not_lt (fun hl => h ⟨b, hb, hl⟩)⟩
  obtain ⟨a, ha⟩ := h
  exact this _ a ha (Nat.le_refl _)

theorem exists_max (P : VSet n) (r : Fin n → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → r b ≤ r a := by
  obtain ⟨a, ha, hm⟩ := exists_min P (fun a => sum r - r a) h
  refine ⟨a, ha, fun b hb => ?_⟩
  have h1 := hm b hb
  have h2 := le_sum r a
  have h3 := le_sum r b
  omega

/-! ### Connectivity inside a vertex set -/

inductive Conn (G : Rel n) (U : VSet n) : Fin n → Fin n → Prop where
  | refl {u} : U u → Conn G U u u
  | step {u v w} : Conn G U u v → G v w → U w → Conn G U u w

variable {G H : Rel n} {U A B : VSet n} {x y z : Fin n} {p q : Nat}

theorem Conn.trans (a : Conn G U x y) (b : Conn G U y z) : Conn G U x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem Conn.live (a : Conn G U x y) : U x ∧ U y := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem Conn.symm (hs : Simple G) (a : Conn G U x y) : Conn G U y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih => exact .trans (.step (.refl hw) (hs.2 _ _ he) b.live.2) ih

/-- Paths starting in a closed subset stay there. -/
theorem Conn.lift (hx : A x) (h : ∀ u v, A u → U u → U v → G u v → A v ∧ B v ∧ H u v)
    (hb : B x) (a : Conn G U x y) : A y ∧ Conn H B x y := by
  induction a with
  | refl => exact ⟨hx, .refl hb⟩
  | step b he hw ih =>
    have := h _ _ ih.1 b.live.2 hw he
    exact ⟨this.1, .step ih.2 this.2.2 this.2.1⟩

theorem Conn.mono (h : ∀ u, A u → U u) (a : Conn G A x y) : Conn G U x y :=
  (Conn.lift (A := fun _ => True) trivial (fun _ v _ _ hv e => ⟨trivial, h v hv, e⟩)
    (h _ a.live.1) a).2

theorem conn_of_reach {X : List (Fin n)} (a : Reach G X x y) :
    Conn G (fun v => v ∉ X) x y := by
  induction a with
  | refl h => exact .refl h
  | step _ he hw ih => exact .step ih he hw

theorem reach_of_conn {X : List (Fin n)} (h : ∀ v, U v → v ∉ X) (a : Conn G U x y) :
    Reach G X x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

/-- The least vertex of a component. -/
def Lead (G : Rel n) (U : VSet n) (v : Fin n) : Prop :=
  U v ∧ ∀ u : Fin n, u.val < v.val → ¬ Conn G U u v

theorem exists_lead : ∀ v, U v → ∃ l, Lead G U l ∧ Conn G U l v := by
  have : ∀ m (v : Fin n), v.val ≤ m → U v → ∃ l, Lead G U l ∧ Conn G U l v := by
    intro m
    induction m with
    | zero => exact fun v hv hu => ⟨v, ⟨hu, fun u hl => by omega⟩, .refl hu⟩
    | succ m ih =>
      intro v hv hu
      by_cases h : ∃ u : Fin n, u.val < v.val ∧ Conn G U u v
      · obtain ⟨u, hl, hc⟩ := h
        obtain ⟨l, hl, hc'⟩ := ih u (by omega) hc.live.1
        exact ⟨l, hl, hc'.trans hc⟩
      · exact ⟨v, ⟨hu, fun u hl hc => h ⟨u, hl, hc⟩⟩, .refl hu⟩
  exact fun v => this _ v (Nat.le_refl _)

theorem lead_unique (hs : Simple G) (hx : Lead G U x) (hy : Lead G U y)
    (h : Conn G U x y) : x = y := by
  rcases Nat.lt_trichotomy x.val y.val with a | a | a
  · exact absurd h (hy.2 x a)
  · exact Fin.ext a
  · exact absurd (h.symm hs) (hx.2 y a)

/-- Number of components of the induced graph on U. -/
noncomputable def comp (G : Rel n) (U : VSet n) : Nat := card (Lead G U)

theorem comp_union_le (h : ∀ v, U v ↔ A v ∨ B v) : comp G U ≤ comp G A + comp G B := by
  apply card_union_le
  intro v hv
  rcases (h v).mp hv.1 with a | b
  · exact .inl ⟨a, fun u hl hc => hv.2 u hl (hc.mono (fun w hw => (h w).mpr (.inl hw)))⟩
  · exact .inr ⟨b, fun u hl hc => hv.2 u hl (hc.mono (fun w hw => (h w).mpr (.inr hw)))⟩

theorem comp_separated (hs : Simple G) (h : ∀ v, U v ↔ A v ∨ B v)
    (sep : ∀ a b, A a → B b → a ≠ b ∧ ¬ G a b) :
    comp G A + comp G B ≤ comp G U := by
  apply card_disjoint
  · intro v hv
    refine ⟨(h v).mpr (.inl hv.1), fun u hl hc => hv.2 u hl ?_⟩
    refine Conn.symm hs (Conn.lift (A := A) (B := A) hv.1 ?_ hv.1 (hc.symm hs)).2
    intro a b ha _ hb e
    rcases (h b).mp hb with hb | hb
    · exact ⟨hb, hb, e⟩
    · exact absurd e (sep a b ha hb).2
  · intro v hv
    refine ⟨(h v).mpr (.inr hv.1), fun u hl hc => hv.2 u hl ?_⟩
    refine Conn.symm hs (Conn.lift (A := B) (B := B) hv.1 ?_ hv.1 (hc.symm hs)).2
    intro a b ha _ hb e
    rcases (h b).mp hb with hb | hb
    · exact absurd (hs.2 _ _ e) (sep b a hb ha).2
    · exact ⟨hb, hb, e⟩
  · exact fun v hv hv' => (sep v v hv.1 hv'.1).1 rfl

theorem comp_pos (h : U x) : 1 ≤ comp G U := by
  obtain ⟨l, hl, _⟩ := exists_lead (G := G) x h
  exact card_pos hl

theorem comp_two (hs : Simple G) (hx : U x) (hy : U y) (h : ¬ Conn G U x y) :
    2 ≤ comp G U := by
  obtain ⟨l, hl, hc⟩ := exists_lead (G := G) x hx
  obtain ⟨l', hl', hc'⟩ := exists_lead (G := G) y hy
  refine card_two hl hl' ?_
  rintro rfl
  exact h ((hc.symm hs).trans hc')

theorem comp_clique (hc : ∀ u v, U u → U v → u ≠ v → G u v) : comp G U ≤ 1 := by
  apply Nat.le_of_not_lt
  intro h
  have pos : ∃ a, Lead G U a := by
    apply Classical.byContradiction
    intro no
    have := card_empty (S := Lead G U) (fun v hv => no ⟨v, hv⟩)
    unfold comp at h
    omega
  obtain ⟨a, ha⟩ := pos
  obtain ⟨b, hb, hne⟩ := exists_ne_of_card h a
  rcases Nat.lt_trichotomy a.val b.val with e | e | e
  · exact hb.2 a e (.step (.refl ha.1) (hc _ _ ha.1 hb.1 hne.symm) hb.1)
  · exact hne (Fin.ext e.symm)
  · exact ha.2 b e (.step (.refl hb.1) (hc _ _ hb.1 ha.1 hne) ha.1)

/-- The scaled score `q |U| + p c(G[U])`. -/
noncomputable def score (G : Rel n) (p q : Nat) (U : VSet n) : Nat :=
  q * card U + p * comp G U

theorem score_empty (h : ∀ v, ¬ U v) : score G p q U = 0 := by
  have h1 := card_empty h
  have h2 : comp G U = 0 := card_empty (fun v hv => h v hv.1)
  simp [score, h1, h2]

theorem score_union_le (h : ∀ v, U v ↔ A v ∨ B v) :
    score G p q U ≤ score G p q A + score G p q B := by
  have h1 := Nat.mul_le_mul_left q (card_union_le (fun v hv => (h v).mp hv))
  have h2 := Nat.mul_le_mul_left p (comp_union_le (G := G) h)
  rw [Nat.mul_add] at h1 h2
  unfold score
  omega

theorem score_separated (hs : Simple G) (h : ∀ v, U v ↔ A v ∨ B v)
    (sep : ∀ a b, A a → B b → a ≠ b ∧ ¬ G a b) :
    score G p q A + score G p q B ≤ score G p q U := by
  have h1 := Nat.mul_le_mul_left q (card_disjoint (S := U) (A := A) (B := B)
    (fun v hv => (h v).mpr (.inl hv)) (fun v hv => (h v).mpr (.inr hv))
    (fun v ha hb => (sep v v ha hb).1 rfl))
  have h2 := Nat.mul_le_mul_left p (comp_separated hs h sep)
  rw [Nat.mul_add] at h1 h2
  unfold score
  omega

theorem score_nonempty (h : U x) : q * card U + p ≤ score G p q U := by
  have := Nat.mul_le_mul_left p (comp_pos (G := G) h)
  unfold score
  omega

theorem score_clique (hc : ∀ u v, U u → U v → u ≠ v → G u v) :
    score G p q U ≤ q * card U + p := by
  have := Nat.mul_le_mul_left p (comp_clique hc)
  unfold score
  omega

theorem score_two (hs : Simple G) (hx : U x) (hy : U y) (h : ¬ Conn G U x y) :
    q * card U + 2 * p ≤ score G p q U := by
  have := Nat.mul_le_mul_left p (comp_two hs hx hy h)
  unfold score
  omega

/-- Toughness bounds the score of every disconnected vertex set. -/
theorem tough_score (hs : Simple G) (ht : Tough G p q)
    (hx : U x) (hy : U y) (h : ¬ Conn G U x y) : score G p q U ≤ q * n := by
  obtain ⟨X, ndX, hX, memX⟩ := exists_list (fun v => ¬ U v)
  obtain ⟨L, ndL, hL, memL'⟩ := exists_list (Lead G U)
  have memL : ∀ v, v ∈ L → Lead G U v := fun v => (memL' v).mp
  have many : AtLeast G X L.length := by
    refine ⟨fun i => L[i.val]'i.isLt, fun i hi => ?_, fun i j hij hr => ?_⟩
    · exact (memX _).mp hi (memL _ (List.getElem_mem _)).1
    · have hc : Conn G U _ _ := (conn_of_reach hr).mono (fun v hv =>
        Classical.byContradiction (fun hu => hv ((memX v).mpr hu)))
      have := lead_unique hs (memL _ (List.getElem_mem _)) (memL _ (List.getElem_mem _)) hc
      exact hij (Fin.ext ((List.Nodup.getElem_inj ndL).mp this))
  have bound := ht X ndX L.length (hL ▸ comp_two hs hx hy h) many
  rw [hL, hX] at bound
  have hn := card_compl U
  have : q * card U + q * card (fun v => ¬ U v) = q * n := by rw [← Nat.mul_add, hn]
  unfold score comp
  omega

end ChordalTough
