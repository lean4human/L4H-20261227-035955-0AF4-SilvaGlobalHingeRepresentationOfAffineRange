import Target

private lemma convexOn_affine (m c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => m * x + c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ hab
  have h : m * (a * x + b * y) + c = a * (m * x + c) + b * (m * y + c) := by
    calc m * (a * x + b * y) + c
        = m * (a * x + b * y) + (a + b) * c := by rw [hab, one_mul]
      _ = a * (m * x + c) + b * (m * y + c) := by ring
  exact le_of_eq h

private lemma convexOn_upperEnvelope {ι : Type} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) :
    ConvexOn ℝ Set.univ (silvaUpperEnvelope lines hne slope offset) := by
  classical
  refine Finset.Nonempty.cons_induction ?_ ?_ hne
  · intro i
    have hEq : silvaUpperEnvelope {i} (Finset.singleton_nonempty i) slope offset =
        fun x => slope i * x + offset i := by
      ext x; simp [silvaUpperEnvelope]
    rw [hEq]
    exact convexOn_affine (slope i) (offset i)
  · intro a s ha hs ih
    have hEq : silvaUpperEnvelope (Finset.cons a s ha) (Finset.cons_nonempty ha) slope offset =
        (fun x => slope a * x + offset a) ⊔ silvaUpperEnvelope s hs slope offset := by
      ext x
      simp only [silvaUpperEnvelope, Finset.cons_eq_insert, Pi.sup_apply]
      exact Finset.sup'_insert hs (f := fun i => slope i * x + offset i)
    rw [hEq]
    exact (convexOn_affine (slope a) (offset a)).sup ih

private lemma affineRange_eq_add_upper {ι : Type} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (x : ℝ) :
    silvaAffineRange lines hne slope offset x =
      silvaUpperEnvelope lines hne slope offset x +
      silvaUpperEnvelope lines hne (fun i => -slope i) (fun i => -offset i) x := by
  unfold silvaAffineRange silvaUpperEnvelope
  have hinf : -(lines.inf' hne (fun i => slope i * x + offset i)) =
      lines.sup' hne (fun i => (-slope i) * x + (-offset i)) := by
    have h1 : ∀ i, (-slope i) * x + (-offset i) = -(slope i * x + offset i) := fun i => by ring
    simp_rw [h1]
    apply le_antisymm
    · rw [neg_le, Finset.le_inf'_iff]
      intro i hi
      rw [neg_le]
      exact Finset.le_sup' (fun j => -(slope j * x + offset j)) hi
    · rw [Finset.sup'_le_iff]
      intro i hi
      exact neg_le_neg (Finset.inf'_le (fun j => slope j * x + offset j) hi)
  linarith

private lemma convexOn_affineRange {ι : Type} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) :
    ConvexOn ℝ Set.univ (silvaAffineRange lines hne slope offset) := by
  have hEq : silvaAffineRange lines hne slope offset =
      (fun x => silvaUpperEnvelope lines hne slope offset x +
        silvaUpperEnvelope lines hne (fun i => -slope i) (fun i => -offset i) x) := by
    ext x; exact affineRange_eq_add_upper lines hne slope offset x
  rw [hEq]
  exact (convexOn_upperEnvelope lines hne slope offset).add
    (convexOn_upperEnvelope lines hne (fun i => -slope i) (fun i => -offset i))

private lemma line_dom_on_interval {ι : Type} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (S : Finset ℝ)
    (hS : ∀ i ∈ lines, ∀ j ∈ lines, slope i ≠ slope j →
      (offset j - offset i) / (slope i - slope j) ∈ S)
    (m x : ℝ) (i0 : ι) (hi0 : i0 ∈ lines)
    (hmax : ∀ j ∈ lines, slope j * m + offset j ≤ slope i0 * m + offset i0)
    (hno : ∀ r ∈ S, ¬ (min m x < r ∧ r < max m x))
    (hneq : m ∉ S) :
    silvaUpperEnvelope lines hne slope offset x = slope i0 * x + offset i0 := by
  apply le_antisymm
  · unfold silvaUpperEnvelope
    rw [Finset.sup'_le_iff]
    intro j hj
    by_cases hslope : slope i0 = slope j
    · have hm := hmax j hj
      rw [hslope] at hm ⊢
      linarith
    · set A := slope i0 - slope j
      set B := offset i0 - offset j
      have hA : A ≠ 0 := sub_ne_zero.mpr hslope
      set r := (offset j - offset i0) / (slope i0 - slope j)
      have hrS : r ∈ S := hS i0 hi0 j hj hslope
      have hAr : A * r + B = 0 := by
        dsimp [A, B, r]
        field_simp [hA]
        ring
      have hm_ge : 0 ≤ A * (m - r) := by
        have hm := hmax j hj
        have : A * (m - r) = (slope i0 * m + offset i0) - (slope j * m + offset j) := by
          linarith [hAr]
        linarith
      have hmr_ne : m ≠ r := fun h => hneq (h ▸ hrS)
      have hnot := hno r hrS
      have hgoal : 0 ≤ A * (x - r) := by
        rcases lt_or_gt_of_ne hmr_ne with hlt | hgt
        · -- m < r, so x ≤ r (otherwise min m x = m < r < x = max m x)
          have hxr : x ≤ r := by
            by_contra h
            push Not at h
            exact hnot ⟨by rw [min_eq_left (lt_trans hlt h).le]; exact hlt,
              by rw [max_eq_right (lt_trans hlt h).le]; exact h⟩
          have hA_le : A ≤ 0 := by nlinarith
          nlinarith
        · -- r < m, so r ≤ x
          have hrx : r ≤ x := by
            by_contra h
            push Not at h
            exact hnot ⟨by rw [min_eq_right (lt_trans h hgt).le]; exact h,
              by rw [max_eq_left (lt_trans h hgt).le]; exact hgt⟩
          have hA_ge : 0 ≤ A := by nlinarith
          nlinarith
      have : A * (x - r) = (slope i0 * x + offset i0) - (slope j * x + offset j) := by
        linarith [hAr]
      linarith
  · exact Finset.le_sup' (fun j => slope j * x + offset j) hi0

private lemma upperEnvelope_hinge_rep {ι : Type} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i ∈ lines, |slope i| ≤ M) :
    ∃ (a b : ℝ) (terms : List (ℝ × ℝ)),
      -M ≤ b ∧
      (∀ p ∈ terms, 0 ≤ p.2) ∧
      b + silvaRangeTotalWeight terms ≤ M ∧
      (∀ x, silvaUpperEnvelope lines hne slope offset x = a + b * x + silvaRangeHingeSum terms x) := by
  classical
  set S : Finset ℝ :=
    (lines.product lines).image (fun p => (offset p.2 - offset p.1) / (slope p.1 - slope p.2))
  have hS : ∀ i ∈ lines, ∀ j ∈ lines, slope i ≠ slope j →
      (offset j - offset i) / (slope i - slope j) ∈ S := by
    intro i hi j hj _
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
  set xs : List ℝ := S.sort (· ≤ ·)
  have hxs_le : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hxs_nd : xs.Nodup := S.sort_nodup (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) :=
    (hxs_le.and hxs_nd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hxs_mem : ∀ r : ℝ, r ∈ xs ↔ r ∈ S := fun r => S.mem_sort (· ≤ ·)
  set k := xs.length
  -- Sample point for piece r (0 ≤ r ≤ k)
  let sample : Fin (k + 1) → ℝ := fun r =>
    if hk : k = 0 then 0
    else if hr0 : r.val = 0 then xs[0]'(Nat.pos_of_ne_zero hk) - 1
    else if hrk : r.val = k then xs[k - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos) + 1
    else (xs[r.val - 1]'(by omega) + xs[r.val]'(by omega)) / 2
  -- Maximizing index at each sample point
  have hpick : ∀ r : Fin (k + 1), ∃ i ∈ lines,
      ∀ j ∈ lines, slope j * sample r + offset j ≤ slope i * sample r + offset i := by
    intro r
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j => slope j * sample r + offset j)
    refine ⟨i, hi, fun j hj => ?_⟩
    rw [← heq]
    exact Finset.le_sup' (fun l => slope l * sample r + offset l) hj
  choose idx hidx_mem hidx_max using hpick
  let s : Fin (k + 1) → ℝ := fun r => slope (idx r)
  let c : Fin (k + 1) → ℝ := fun r => offset (idx r)
  have hxs_lt : ∀ (p q : ℕ) (hp : p < k) (hq : q < k), p < q → xs[p]'hp < xs[q]'hq := by
    intro p q hp hq hpq
    exact List.pairwise_iff_getElem.mp hxs_sorted p q hp hq hpq
  have hsample_gt : ∀ (r : Fin (k + 1)) (j : ℕ) (hj : j < k), j < r.val → xs[j]'hj < sample r := by
    intro r j hj hjr
    have hk0 : k ≠ 0 := by omega
    have hr0 : r.val ≠ 0 := by omega
    dsimp [sample]
    simp only [hk0, hr0, ↓reduceDIte, ↓reduceIte]
    split_ifs with hrk
    · have hjle : j ≤ k - 1 := by omega
      rcases eq_or_lt_of_le hjle with rfl | hlt
      · linarith
      · linarith [hxs_lt j (k - 1) hj (by omega) hlt]
    · have hjle : j ≤ r.val - 1 := by omega
      have h1 : xs[j]'hj ≤ xs[r.val - 1]'(by omega) := by
        rcases eq_or_lt_of_le hjle with rfl | hlt
        · exact le_rfl
        · exact (hxs_lt j (r.val - 1) hj (by omega) hlt).le
      have h2 : xs[r.val - 1]'(by omega) < xs[r.val]'(by omega) :=
        hxs_lt (r.val - 1) r.val (by omega) (by omega) (by omega)
      linarith
  have hsample_lt : ∀ (r : Fin (k + 1)) (j : ℕ) (hj : j < k), r.val ≤ j → sample r < xs[j]'hj := by
    intro r j hj hrj
    have hk0 : k ≠ 0 := by omega
    dsimp [sample]
    simp only [hk0, ↓reduceDIte]
    split_ifs with hr0 hrk
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · linarith
      · linarith [hxs_lt 0 j (by omega) hj hpos]
    · omega
    · have h1 : xs[r.val - 1]'(by omega) < xs[r.val]'(by omega) :=
        hxs_lt (r.val - 1) r.val (by omega) (by omega) (by omega)
      have h2 : xs[r.val]'(by omega) ≤ xs[j]'hj := by
        rcases eq_or_lt_of_le hrj with rfl | hlt
        · exact le_rfl
        · exact (hxs_lt r.val j (by omega) hj hlt).le
      linarith
  have hsample_not_mem : ∀ r : Fin (k + 1), sample r ∉ S := by
    intro r hmem
    rw [← hxs_mem] at hmem
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    rcases lt_or_ge j r.val with hlt | hge
    · linarith [hsample_gt r j hj hlt]
    · linarith [hsample_lt r j hj hge]
  -- Piece dominance: if x is in closed piece r, then U x = s r * x + c r
  have hpiece : ∀ (r : Fin (k + 1)) (x : ℝ),
      (∀ (j : ℕ) (hj : j < k), j < r.val → xs[j]'hj ≤ x) →
      (∀ (j : ℕ) (hj : j < k), r.val ≤ j → x ≤ xs[j]'hj) →
      silvaUpperEnvelope lines hne slope offset x = s r * x + c r := by
    intro r x hlo hhi
    apply line_dom_on_interval lines hne slope offset S hS (sample r) x (idx r) (hidx_mem r) (hidx_max r)
    · intro v hv hbtwn
      rw [← hxs_mem] at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      rcases lt_or_ge j r.val with hlt | hge
      · have h1 := hsample_gt r j hj hlt
        have h2 := hlo j hj hlt
        have hmin : xs[j]'hj ≤ min (sample r) x := le_min h1.le h2
        linarith [hbtwn.1]
      · have h1 := hsample_lt r j hj hge
        have h2 := hhi j hj hge
        have hmax' : max (sample r) x ≤ xs[j]'hj := max_le h1.le h2
        linarith [hbtwn.2]
    · exact hsample_not_mem r
  -- Continuity at each breakpoint xs[j]
  have hcont : ∀ (j : ℕ) (hj : j < k),
      s ⟨j, by omega⟩ * xs[j]'hj + c ⟨j, by omega⟩ =
      s ⟨j + 1, by omega⟩ * xs[j]'hj + c ⟨j + 1, by omega⟩ := by
    intro j hj
    have hL : silvaUpperEnvelope lines hne slope offset (xs[j]'hj) =
        s ⟨j, by omega⟩ * xs[j]'hj + c ⟨j, by omega⟩ := by
      apply hpiece ⟨j, by omega⟩
      · intro i hi hij; exact (hxs_lt i j hi hj hij).le
      · intro i hi hji
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact le_rfl
        · exact (hxs_lt j i hj hi hlt).le
    have hR : silvaUpperEnvelope lines hne slope offset (xs[j]'hj) =
        s ⟨j + 1, by omega⟩ * xs[j]'hj + c ⟨j + 1, by omega⟩ := by
      apply hpiece ⟨j + 1, by omega⟩
      · intro i hi hij
        dsimp only at hij
        have : i ≤ j := by omega
        rcases eq_or_lt_of_le this with rfl | hlt
        · exact le_rfl
        · exact (hxs_lt i j hi hj hlt).le
      · intro i hi hji
        dsimp only at hji
        exact (hxs_lt j i hj hi (by omega)).le
    linarith
  -- Monotonicity of slopes: s j ≤ s (j + 1)
  have hmono : ∀ (j : ℕ) (hj : j < k),
      s ⟨j, by omega⟩ ≤ s ⟨j + 1, by omega⟩ := by
    intro j hj
    have hgt : xs[j]'hj < sample ⟨j + 1, by omega⟩ := hsample_gt ⟨j + 1, by omega⟩ j hj (Nat.lt_succ_self j)
    have hle : s ⟨j, by omega⟩ * sample ⟨j + 1, by omega⟩ + c ⟨j, by omega⟩ ≤
        s ⟨j + 1, by omega⟩ * sample ⟨j + 1, by omega⟩ + c ⟨j + 1, by omega⟩ :=
      hidx_max ⟨j + 1, by omega⟩ (idx ⟨j, by omega⟩) (hidx_mem ⟨j, by omega⟩)
    have heq := hcont j hj
    have hprod : 0 ≤ (s ⟨j + 1, by omega⟩ - s ⟨j, by omega⟩) * (sample ⟨j + 1, by omega⟩ - xs[j]'hj) := by
      linarith
    nlinarith
  -- Construct terms list
  let terms : List (ℝ × ℝ) :=
    List.ofFn (fun j : Fin k => (xs[j.val]'j.isLt, s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩))
  refine ⟨c ⟨0, Nat.zero_lt_succ k⟩, s ⟨0, Nat.zero_lt_succ k⟩, terms, ?_, ?_, ?_, ?_⟩
  · -- -M ≤ s 0
    exact (abs_le.mp (hb (idx ⟨0, Nat.zero_lt_succ k⟩) (hidx_mem _))).1
  · -- all weights ≥ 0
    intro p hp
    simp only [terms, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    linarith [hmono j.val j.isLt]
  · -- s 0 + totalWeight ≤ M
    have hW : silvaRangeTotalWeight terms =
        s ⟨k, Nat.lt_succ_self k⟩ - s ⟨0, Nat.zero_lt_succ k⟩ := by
      unfold silvaRangeTotalWeight
      dsimp [terms]
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_def]
      let sN : ℕ → ℝ := fun j => if h : j ≤ k then s ⟨j, Nat.lt_succ_of_le h⟩ else 0
      have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, (sN (j + 1) - sN j)) = sN n - sN 0 := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      have hfin : (∑ j : Fin k, (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩)) =
          ∑ j ∈ Finset.range k, (sN (j + 1) - sN j) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => sN (j + 1) - sN j)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [sN]
        have h1 : j.val + 1 ≤ k := j.isLt
        have h2 : j.val ≤ k := le_of_lt j.isLt
        simp only [h1, h2, ↓reduceDIte]
      rw [hfin, htele k]
      dsimp only [sN]
      simp only [le_refl, Nat.zero_le, ↓reduceDIte]
      rfl
    rw [hW]
    have hsk : s ⟨k, Nat.lt_succ_self k⟩ ≤ M :=
      (abs_le.mp (hb (idx ⟨k, Nat.lt_succ_self k⟩) (hidx_mem _))).2
    linarith
  · -- Exact representation for every x : ℝ
    intro x
    -- Find piece r : Fin (k + 1) containing x: count how many j < k have xs[j] ≤ x
    let rNat := (Finset.univ.filter (fun j : Fin k => xs[j.val]'j.isLt ≤ x)).card
    have hrle : rNat ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => xs[j.val]'j.isLt ≤ x))
    let r : Fin (k + 1) := ⟨rNat, Nat.lt_succ_of_le hrle⟩
    have hfilt : ∀ j : Fin k, xs[j.val]'j.isLt ≤ x ↔ j.val < rNat := by
      intro j
      constructor
      · intro hjx
        have hsub : Finset.univ.filter (fun i : Fin k => i.val ≤ j.val) ⊆
            Finset.univ.filter (fun i : Fin k => xs[i.val]'i.isLt ≤ x) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases eq_or_lt_of_le hi with heq | hlt
          · have : i = j := Fin.ext heq; subst this; exact hjx
          · exact le_trans (hxs_lt i.val j.val i.isLt j.isLt hlt).le hjx
        have hcard := Finset.card_le_card hsub
        have hcard_le : (Finset.univ.filter (fun i : Fin k => i.val ≤ j.val)).card = j.val + 1 := by
          have : (Finset.univ.filter (fun i : Fin k => i.val ≤ j.val)) =
              (Finset.range (j.val + 1)).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; have := j.isLt; omega⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, by omega, rfl⟩
            · rintro ⟨m, hm, rfl⟩; dsimp only; omega
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        omega
      · intro hjlt
        by_contra hnot
        push Not at hnot
        have hsub : Finset.univ.filter (fun i : Fin k => xs[i.val]'i.isLt ≤ x) ⊆
            Finset.univ.filter (fun i : Fin k => i.val < j.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · have : i = j := Fin.ext heq.symm; subst this; linarith
          · linarith [hxs_lt j.val i.val j.isLt i.isLt hlt]
        have hcard := Finset.card_le_card hsub
        have hcard_lt : (Finset.univ.filter (fun i : Fin k => i.val < j.val)).card = j.val := by
          have : (Finset.univ.filter (fun i : Fin k => i.val < j.val)) =
              (Finset.range j.val).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; have := j.isLt; omega⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, hi, rfl⟩
            · rintro ⟨m, hm, rfl⟩; exact hm
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        omega
    have hU : silvaUpperEnvelope lines hne slope offset x = s r * x + c r := by
      apply hpiece r x
      · intro j hj hlt; exact (hfilt ⟨j, hj⟩).mpr hlt
      · intro j hj hge
        by_contra hnot
        push Not at hnot
        have hlt := (hfilt ⟨j, hj⟩).mp hnot.le
        dsimp only [r] at hge
        dsimp only at hlt
        omega
    rw [hU]
    unfold silvaRangeHingeSum
    dsimp [terms]
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    let fN : ℕ → ℝ := fun j => if h : j ≤ k then s ⟨j, Nat.lt_succ_of_le h⟩ * x + c ⟨j, Nat.lt_succ_of_le h⟩ else 0
    have hsum : (∑ j : Fin k, (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * max (x - xs[j.val]'j.isLt) 0) =
        ∑ j ∈ Finset.range rNat, (fN (j + 1) - fN j) := by
      have hfin2 : (∑ j : Fin k, (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * max (x - xs[j.val]'j.isLt) 0) =
          ∑ j ∈ Finset.range k, (if h : j < k then (s ⟨j + 1, by omega⟩ - s ⟨j, by omega⟩) * max (x - xs[j]'h) 0 else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        simp only [j.isLt, ↓reduceDIte]
      rw [hfin2]
      rw [← Finset.sum_range_add_sum_Ico _ hrle]
      have hzero : (∑ j ∈ Finset.Ico rNat k,
          if h : j < k then (s ⟨j + 1, by omega⟩ - s ⟨j, by omega⟩) * max (x - xs[j]'h) 0 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < k := (Finset.mem_Ico.mp hj).2
        have hjge : rNat ≤ j := (Finset.mem_Ico.mp hj).1
        simp only [hjlt, ↓reduceDIte]
        have hxle : x ≤ xs[j]'hjlt := by
          by_contra hnot; push Not at hnot
          have hlt := (hfilt ⟨j, hjlt⟩).mp hnot.le
          dsimp only at hlt
          omega
        have hmax0 : max (x - xs[j]'hjlt) 0 = 0 := max_eq_right (by linarith)
        rw [hmax0, mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j < rNat := Finset.mem_range.mp hj
      have hjk : j < k := lt_of_lt_of_le hjr hrle
      simp only [hjk, ↓reduceDIte]
      have hle : xs[j]'hjk ≤ x := (hfilt ⟨j, hjk⟩).mpr hjr
      rw [max_eq_left (by linarith)]
      dsimp only [fN]
      have h1 : j + 1 ≤ k := hjk
      have h2 : j ≤ k := le_of_lt hjk
      simp only [h1, h2, ↓reduceDIte]
      linarith [hcont j hjk]
    rw [hsum]
    have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, (fN (j + 1) - fN j)) = fN n - fN 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htele rNat]
    dsimp only [fN, r]
    simp only [hrle, Nat.zero_le, ↓reduceDIte]
    dsimp [r]
    ring

private lemma hingeSum_diff_eq (terms : List (ℝ × ℝ)) (x y : ℝ)
    (h : ∀ p ∈ terms, p.1 ≤ x ↔ p.1 ≤ y) :
    silvaRangeHingeSum terms y - silvaRangeHingeSum terms x =
      ((terms.map (fun p => if p.1 ≤ x then p.2 else 0)).sum) * (y - x) := by
  induction terms with
  | nil => simp [silvaRangeHingeSum]
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 ≤ x ↔ q.1 ≤ y := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [silvaRangeHingeSum, List.map_cons, List.sum_cons] at ih ⊢
    have hterm : p.2 * max (y - p.1) 0 - p.2 * max (x - p.1) 0 =
        (if p.1 ≤ x then p.2 else 0) * (y - x) := by
      by_cases hpx : p.1 ≤ x
      · have hpy : p.1 ≤ y := hp.mp hpx
        rw [if_pos hpx, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hpy : ¬ p.1 ≤ y := fun hy => hpx (hp.mpr hy)
        rw [if_neg hpx, max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    linarith [ih hps]

private lemma sum_ite_le_bounds (terms : List (ℝ × ℝ)) (x : ℝ) (hnn : ∀ p ∈ terms, 0 ≤ p.2) :
    0 ≤ (terms.map (fun p => if p.1 ≤ x then p.2 else 0)).sum ∧
    (terms.map (fun p => if p.1 ≤ x then p.2 else 0)).sum ≤ silvaRangeTotalWeight terms := by
  induction terms with
  | nil => simp [silvaRangeTotalWeight]
  | cons p ps ih =>
    have hp : 0 ≤ p.2 := hnn p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
    simp only [silvaRangeTotalWeight, List.map_cons, List.sum_cons] at hps ⊢
    split_ifs <;> constructor <;> linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro ι lines hne slope offset M hM hb
  refine ⟨convexOn_affineRange lines hne slope offset, ?_⟩
  obtain ⟨a1, b1, t1, hb1, ht1_nn, hW1, hU1⟩ :=
    upperEnvelope_hinge_rep lines hne slope offset M hM hb
  have hbneg : ∀ i ∈ lines, |-slope i| ≤ M := by
    intro i hi; rw [abs_neg]; exact hb i hi
  obtain ⟨a2, b2, t2, hb2, ht2_nn, hW2, hU2⟩ :=
    upperEnvelope_hinge_rep lines hne (fun i => -slope i) (fun i => -offset i) M hM hbneg
  refine ⟨a1 + a2, b1 + b2, t1 ++ t2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact ht1_nn p h1
    · exact ht2_nn p h2
  · unfold silvaRangeTotalWeight at hW1 hW2 ⊢
    rw [List.map_append, List.sum_append]
    linarith
  · intro x
    rw [affineRange_eq_add_upper, hU1 x, hU2 x]
    unfold silvaRangeHingeSum
    rw [List.map_append, List.sum_append]
    ring
  · intro x
    let d := (b1 + b2) + ((t1 ++ t2).map (fun p => if p.1 ≤ x then p.2 else 0)).sum
    have hnn : ∀ p ∈ t1 ++ t2, 0 ≤ p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact ht1_nn p h1
      · exact ht2_nn p h2
    have hbounds := sum_ite_le_bounds (t1 ++ t2) x hnn
    have hWtot : silvaRangeTotalWeight (t1 ++ t2) =
        silvaRangeTotalWeight t1 + silvaRangeTotalWeight t2 := by
      unfold silvaRangeTotalWeight
      rw [List.map_append, List.sum_append]
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · dsimp [d]; linarith [hbounds.1]
    · dsimp [d]; linarith [hbounds.2, hWtot]
    · intro y hy
      have hRx : silvaAffineRange lines hne slope offset x =
          (a1 + a2) + (b1 + b2) * x + silvaRangeHingeSum (t1 ++ t2) x := by
        rw [affineRange_eq_add_upper, hU1 x, hU2 x]
        unfold silvaRangeHingeSum
        rw [List.map_append, List.sum_append]
        ring
      have hRy : silvaAffineRange lines hne slope offset y =
          (a1 + a2) + (b1 + b2) * y + silvaRangeHingeSum (t1 ++ t2) y := by
        rw [affineRange_eq_add_upper, hU1 y, hU2 y]
        unfold silvaRangeHingeSum
        rw [List.map_append, List.sum_append]
        ring
      rw [hRy, hRx]
      have hdiff := hingeSum_diff_eq (t1 ++ t2) x y hy
      dsimp [d]
      linarith
