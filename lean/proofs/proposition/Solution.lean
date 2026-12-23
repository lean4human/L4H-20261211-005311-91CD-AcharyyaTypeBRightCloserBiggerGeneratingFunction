import Target

private noncomputable def qInt (t : Polynomial ℕ) (m : ℕ) : Polynomial ℕ :=
  (Finset.range m).sum fun a => t ^ a

private lemma qInt_zero (t : Polynomial ℕ) : qInt t 0 = 0 := by
  simp [qInt]

private lemma qInt_succ (t : Polynomial ℕ) (m : ℕ) :
    qInt t (m + 1) = qInt t m + t ^ m := by
  simp [qInt, Finset.sum_range_succ]

private lemma qInt_two_mul_add_one (q : Polynomial ℕ) (c : ℕ) :
    qInt q (2 * c + 1) = q ^ (2 * c) + (1 + q) * qInt (q ^ 2) c := by
  induction c with
  | zero => simp [qInt]
  | succ c ih =>
    have h1 : 2 * (c + 1) + 1 = (2 * c + 1) + 1 + 1 := by omega
    rw [h1, qInt_succ, qInt_succ, ih, qInt_succ]
    have hpow : (q ^ 2) ^ c = q ^ (2 * c) := by rw [← pow_mul]
    rw [hpow]
    ring

private def cntAbove (MX : Finset ℕ) (x : ℕ) : ℕ :=
  (MX.filter fun M => x < M).card

private lemma cntAbove_erase_of_le {MX : Finset ℕ} {m x : ℕ} (hm : m ≤ x) :
    cntAbove (MX.erase m) x = cntAbove MX x := by
  unfold cntAbove
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hM⟩, hlt⟩; exact ⟨hM, hlt⟩
  · rintro ⟨hM, hlt⟩; exact ⟨⟨by omega, hM⟩, hlt⟩

private lemma cntAbove_erase_of_lt {MX : Finset ℕ} {m x : ℕ} (hm : m ∈ MX) (hx : x < m) :
    cntAbove (MX.erase m) x + 1 = cntAbove MX x := by
  unfold cntAbove
  have h1 : (MX.filter fun M => x < M).erase m = (MX.erase m).filter fun M => x < M := by
    ext M; simp [and_assoc]
  rw [← h1]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hm, hx⟩)

private lemma cntAbove_eq_card {MX : Finset ℕ} {x : ℕ} (h : ∀ M ∈ MX, x < M) :
    cntAbove MX x = MX.card := by
  unfold cntAbove
  rw [Finset.filter_true_of_mem h]

private lemma sum_pow_cntAbove (t : Polynomial ℕ) :
    ∀ (n : ℕ) (MX : Finset ℕ), MX.card = n →
      MX.sum (fun M => t ^ cntAbove MX M) = qInt t n := by
  intro n
  induction n with
  | zero =>
    intro MX hcard
    rw [Finset.card_eq_zero.mp hcard]
    simp [qInt_zero]
  | succ n ih =>
    intro MX hcard
    have hne : MX.Nonempty := Finset.card_pos.mp (by omega)
    let m := MX.min' hne
    have hm : m ∈ MX := Finset.min'_mem MX hne
    let MX' := MX.erase m
    have hcard' : MX'.card = n := by
      have h1 : MX'.card = MX.card - 1 := Finset.card_erase_of_mem hm
      omega
    rw [← Finset.add_sum_erase MX (fun M => t ^ cntAbove MX M) hm]
    have hmin : cntAbove MX m = n := by
      have hsub : MX.filter (fun M => m < M) = MX' := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_erase, MX']
        constructor
        · rintro ⟨hM, hlt⟩; exact ⟨by omega, hM⟩
        · rintro ⟨hneM, hM⟩
          have hle : m ≤ M := Finset.min'_le MX M hM
          exact ⟨hM, by omega⟩
      unfold cntAbove
      rw [hsub, hcard']
    rw [hmin]
    have hrest : MX'.sum (fun M => t ^ cntAbove MX M) = MX'.sum (fun M => t ^ cntAbove MX' M) := by
      apply Finset.sum_congr rfl
      intro M hM
      have hle : m ≤ M := Finset.min'_le MX M (Finset.mem_of_mem_erase hM)
      rw [cntAbove_erase_of_le hle]
    rw [hrest, ih MX' hcard', qInt_succ, add_comm]

private noncomputable def prodMX (t : Polynomial ℕ) (S MX : Finset ℕ) : Polynomial ℕ :=
  (S \ MX).prod fun x => qInt t (cntAbove MX x)

private noncomputable def prodMX_B (q : Polynomial ℕ) (S MX : Finset ℕ) : Polynomial ℕ :=
  (S \ MX).prod fun x => qInt q (2 * cntAbove MX x + 1)

private noncomputable def qStirlingAux (q : Polynomial ℕ) : ℕ → ℕ → Polynomial ℕ :=
  Nat.rec (motive := fun _ => ℕ → Polynomial ℕ)
    (fun j => if j = 0 then 1 else 0)
    (fun _ prev j =>
      let stayTerm := ((Finset.range (2 * j + 1)).sum fun a => q ^ a) * prev j
      match j with
      | 0 => stayTerm
      | Nat.succ h => prev h + stayTerm)

private noncomputable def F_B (q : Polynomial ℕ) (S : Finset ℕ) (k : ℕ) : Polynomial ℕ :=
  (S.powersetCard k).sum fun MX => prodMX_B q S MX

private lemma F_B_eq_qStirling (q : Polynomial ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → ∀ k, F_B q S k = qStirlingAux q n k := by
  intro n
  induction n with
  | zero =>
    intro S hS k
    rw [Finset.card_eq_zero.mp hS]
    unfold F_B prodMX_B qStirlingAux
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    intro S hS k
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    let S' := S.erase m
    have hS' : S'.card = n := by
      have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hm
      omega
    have hsplit : F_B q S k =
        ((S.powersetCard k).filter fun MX => m ∈ MX).sum (fun MX => prodMX_B q S MX) +
        ((S.powersetCard k).filter fun MX => m ∉ MX).sum (fun MX => prodMX_B q S MX) := by
      unfold F_B
      exact (Finset.sum_filter_add_sum_filter_not (S.powersetCard k) (fun MX => m ∈ MX) _).symm
    have hnot : ((S.powersetCard k).filter fun MX => m ∉ MX).sum (fun MX => prodMX_B q S MX) =
        qInt q (2 * k + 1) * F_B q S' k := by
      have hset : (S.powersetCard k).filter (fun MX => m ∉ MX) = S'.powersetCard k := by
        ext MX
        simp only [Finset.mem_filter, Finset.mem_powersetCard, S', Finset.subset_erase]
        tauto
      rw [hset, F_B, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro MX hMX
      rcases Finset.mem_powersetCard.mp hMX with ⟨hsub, hcard⟩
      have hm_not : m ∉ MX := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      have hsdiff : S \ MX = insert m (S' \ MX) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, S']
        by_cases hx : x = m
        · subst hx; simp [hm, hm_not]
        · simp [hx]
      have hm_not_sdiff : m ∉ S' \ MX := by simp [S']
      unfold prodMX_B
      rw [hsdiff, Finset.prod_insert hm_not_sdiff]
      have hcnt : cntAbove MX m = k := by
        rw [← hcard]
        apply cntAbove_eq_card
        intro M hM
        have hM' := Finset.mem_erase.mp (hsub hM)
        have hle : m ≤ M := Finset.min'_le S M hM'.2
        omega
      rw [hcnt]
    rw [hsplit, hnot, ih S' hS' k]
    cases k with
    | zero =>
      have hempty : (S.powersetCard 0).filter (fun MX => m ∈ MX) = ∅ := by
        ext MX
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, rfl⟩
        simp
      rw [hempty, Finset.sum_empty]
      simp [qStirlingAux, qInt]
    | succ h =>
      have hmem : ((S.powersetCard (h + 1)).filter fun MX => m ∈ MX).sum
          (fun MX => prodMX_B q S MX) = F_B q S' h := by
        unfold F_B
        apply Finset.sum_bij (fun MX _ => MX.erase m)
        · intro MX hMX
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hMX
          rcases hMX with ⟨⟨hsub, hcard⟩, hmMX⟩
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hne', hx'⟩
            exact Finset.mem_erase.mpr ⟨hne', hsub hx'⟩
          · have h1 := Finset.card_erase_of_mem hmMX
            omega
        · intro MX1 hMX1 MX2 hMX2 heq
          simp only [Finset.mem_filter] at hMX1 hMX2
          rw [← Finset.insert_erase hMX1.2, ← Finset.insert_erase hMX2.2, heq]
        · intro MX' hMX'
          rcases Finset.mem_powersetCard.mp hMX' with ⟨hsub, hcard⟩
          have hm_not : m ∉ MX' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          refine ⟨insert m MX', ?_, Finset.erase_insert hm_not⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self m MX'⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hm
            · exact Finset.mem_of_mem_erase (hsub hx')
          · rw [Finset.card_insert_of_notMem hm_not, hcard]
        · intro MX hMX
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hMX
          have hsdiff : S \ MX = S' \ MX.erase m := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_erase, S']
            by_cases hx : x = m
            · subst hx; simp [hMX.2]
            · simp [hx]
          unfold prodMX_B
          rw [hsdiff]
          apply Finset.prod_congr rfl
          intro x hx
          have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
          have hle : m ≤ x := Finset.min'_le S x hxS
          rw [cntAbove_erase_of_le hle]
      rw [hmem, ih S' hS' h]
      simp [qStirlingAux, qInt]

private lemma step3_recombine (q : Polynomial ℕ) (S MX : Finset ℕ) :
    (S \ MX).powerset.sum (fun P0 =>
      q ^ (2 * P0.sum (cntAbove MX)) *
      (1 + q) ^ ((S \ MX) \ P0).card *
      prodMX (q ^ 2) (S \ P0) MX) = prodMX_B q S MX := by
  let R := S \ MX
  have h1 : ∀ P0 ∈ R.powerset,
      q ^ (2 * P0.sum (cntAbove MX)) *
      (1 + q) ^ (R \ P0).card *
      prodMX (q ^ 2) (S \ P0) MX =
      (P0.prod fun x => q ^ (2 * cntAbove MX x)) *
      ((R \ P0).prod fun x => (1 + q) * qInt (q ^ 2) (cntAbove MX x)) := by
    intro P0 _
    have hsdiff : (S \ P0) \ MX = R \ P0 := by
      ext x
      simp only [Finset.mem_sdiff, R]
      tauto
    unfold prodMX
    rw [hsdiff, Finset.prod_mul_distrib, Finset.prod_const]
    have hpow : q ^ (2 * P0.sum (cntAbove MX)) = P0.prod fun x => q ^ (2 * cntAbove MX x) := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    rw [hpow, mul_assoc]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.prod_add (s := R) (f := fun x => q ^ (2 * cntAbove MX x))
        (g := fun x => (1 + q) * qInt (q ^ 2) (cntAbove MX x))]
  unfold prodMX_B
  apply Finset.prod_congr rfl
  intro x _
  exact (qInt_two_mul_add_one q (cntAbove MX x)).symm

private def typeAParts : ℕ → Finset ℕ → Finset ℕ → Finset (List (Finset ℕ))
  | 0, S, MX => if S = ∅ ∧ MX = ∅ then {[]} else ∅
  | k + 1, S, MX =>
    if hS : S.Nonempty then
      let smin := S.min' hS
      let M1s := if smin ∈ MX then {smin} else MX
      M1s.biUnion fun M1 =>
        let B := (S \ MX).filter fun x => smin < x ∧ x < M1
        B.powerset.biUnion fun A =>
          let P1 := insert smin (insert M1 A)
          (typeAParts k (S \ P1) (MX.erase M1)).image fun rest => P1 :: rest
    else ∅

private def rcbPos : List (Finset ℕ) → ℕ
  | [] => 0
  | P1 :: rest => (P1.sum fun x => (rest.filter fun b => x < b.sup id).length) + rcbPos rest

private lemma sup_insert_insert_eq {smin M1 : ℕ} {A : Finset ℕ}
    (h1 : smin ≤ M1) (hA : ∀ x ∈ A, x < M1) :
    (insert smin (insert M1 A)).sup id = M1 := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxA
    · exact h1
    · exact le_rfl
    · exact le_of_lt (hA x hxA)
  · exact Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_insert_self M1 A))

private lemma typeAParts_maxes :
    ∀ (k : ℕ) (S MX : Finset ℕ), MX ⊆ S →
      ∀ P ∈ typeAParts k S MX,
        (P.map fun b => b.sup id).Nodup ∧ (P.map fun b => b.sup id).toFinset = MX := by
  intro k
  induction k with
  | zero =>
    intro S MX _ P hP
    simp only [typeAParts] at hP
    split_ifs at hP with h
    · rw [Finset.mem_singleton.mp hP]
      simp [h.2]
    · simp at hP
  | succ k ih =>
    intro S MX hMX P hP
    rw [typeAParts] at hP
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte] at hP
      simp only [Finset.mem_biUnion, Finset.mem_image] at hP
      rcases hP with ⟨M1, hM1s, A, hA, rest, hrest, rfl⟩
      have hM1 : M1 ∈ MX := by
        by_cases hs : S.min' hS ∈ MX
        · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hM1s; rw [hM1s]; exact hs
        · simp only [hs, ↓reduceIte] at hM1s; exact hM1s
      have hsubB : A ⊆ (S \ MX).filter (fun x => S.min' hS < x ∧ x < M1) :=
        Finset.mem_powerset.mp hA
      have hP1sup : (insert (S.min' hS) (insert M1 A)).sup id = M1 := by
        apply sup_insert_insert_eq (Finset.min'_le S M1 (hMX hM1))
        intro x hx
        exact (Finset.mem_filter.mp (hsubB hx)).2.2
      have hMX' : MX.erase M1 ⊆ S \ insert (S.min' hS) (insert M1 A) := by
        intro M hM
        rcases Finset.mem_erase.mp hM with ⟨hneM, hMMX⟩
        rw [Finset.mem_sdiff]
        refine ⟨hMX hMMX, ?_⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hneM, ?_⟩
        · intro heq
          subst heq
          by_cases hs : S.min' hS ∈ MX
          · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hM1s
            exact hneM hM1s.symm
          · exact hs hMMX
        · intro hMA
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsubB hMA)).1).2 hMMX
      rcases ih (S \ insert (S.min' hS) (insert M1 A)) (MX.erase M1) hMX' rest hrest with
        ⟨hnodup, hfin⟩
      simp only [List.map_cons, hP1sup, List.nodup_cons, List.toFinset_cons]
      refine ⟨⟨?_, hnodup⟩, ?_⟩
      · intro hmem
        have : M1 ∈ (rest.map fun b => b.sup id).toFinset := List.mem_toFinset.mpr hmem
        rw [hfin] at this
        exact (Finset.mem_erase.mp this).1 rfl
      · rw [hfin, Finset.insert_erase hM1]
    · simp only [hS, ↓reduceDIte] at hP
      simp at hP

private lemma filter_length_eq_cntAbove {rest : List (Finset ℕ)} {MX : Finset ℕ}
    (hnodup : (rest.map fun b => b.sup id).Nodup)
    (hfin : (rest.map fun b => b.sup id).toFinset = MX) (x : ℕ) :
    (rest.filter fun b => x < b.sup id).length = cntAbove MX x := by
  have h1 : (rest.filter fun b => x < b.sup id).length =
      ((rest.map fun b => b.sup id).filter fun M => x < M).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hnodup' : ((rest.map fun b => b.sup id).filter fun M => x < M).Nodup :=
    hnodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup']
  unfold cntAbove
  congr 1
  ext M
  simp [← hfin]

private lemma triangle_step (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  have h1 : 2 * k + k * (k - 1) = (k + 1) * k := by
    cases k with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      rw [this]; ring
  have heven : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      rw [this]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
  omega

private lemma step2_typeA (t : Polynomial ℕ) :
    ∀ (k : ℕ) (S MX : Finset ℕ), MX ⊆ S → MX.card = k →
      (typeAParts k S MX).sum (fun P => t ^ rcbPos P) =
        t ^ (k * (k - 1) / 2) * prodMX t S MX := by
  intro k
  induction k with
  | zero =>
    intro S MX _ hcard
    have hMX0 : MX = ∅ := Finset.card_eq_zero.mp hcard
    subst hMX0
    simp only [typeAParts, Nat.zero_mul, Nat.zero_div, pow_zero, one_mul]
    by_cases hS : S = ∅
    · subst hS; simp [rcbPos, prodMX]
    · simp only [hS, false_and, ↓reduceIte, Finset.sum_empty]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      unfold prodMX
      symm
      apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩)
      simp [cntAbove, qInt_zero]
  | succ k ih =>
    intro S MX hMX hcard
    have hMXne : MX.Nonempty := Finset.card_pos.mp (by omega)
    have hS : S.Nonempty := hMXne.mono hMX
    let smin := S.min' hS
    have hsminS : smin ∈ S := Finset.min'_mem S hS
    have hcard_tri : (k + 1) * (k + 1 - 1) / 2 = (k + 1) * k / 2 := by simp
    rw [hcard_tri]
    by_cases hsminMX : smin ∈ MX
    · -- Case 1: smin ∈ MX, so M1 = smin, B = ∅, P1 = {smin}
      have hBempty : (S \ MX).filter (fun x => smin < x ∧ x < smin) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _ h; omega
      have hP1eq : (insert smin (insert smin ∅) : Finset ℕ) = {smin} := by simp
      have hparts : typeAParts (k + 1) S MX =
          (typeAParts k (S \ {smin}) (MX.erase smin)).image fun rest => {smin} :: rest := by
        rw [typeAParts]
        simp only [hS, ↓reduceDIte, smin, hsminMX, ↓reduceIte, Finset.singleton_biUnion,
          hBempty, Finset.powerset_empty, hP1eq]
      rw [hparts, Finset.sum_image (fun r1 _ r2 _ h => (List.cons.inj h).2)]
      have hMX' : MX.erase smin ⊆ S \ {smin} := by
        intro M hM
        rcases Finset.mem_erase.mp hM with ⟨hne, hMMX⟩
        exact Finset.mem_sdiff.mpr ⟨hMX hMMX, Finset.notMem_singleton.mpr hne⟩
      have hcard' : (MX.erase smin).card = k := by
        have h1 := Finset.card_erase_of_mem hsminMX
        omega
      have hsum : (typeAParts k (S \ {smin}) (MX.erase smin)).sum
          (fun rest => t ^ rcbPos ({smin} :: rest)) =
          t ^ k * (typeAParts k (S \ {smin}) (MX.erase smin)).sum (fun rest => t ^ rcbPos rest) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro rest hrest
        rcases typeAParts_maxes k (S \ {smin}) (MX.erase smin) hMX' rest hrest with ⟨hnodup, hfin⟩
        simp only [rcbPos, Finset.sum_singleton, pow_add]
        congr 2
        rw [filter_length_eq_cntAbove hnodup hfin smin, ← hcard']
        apply cntAbove_eq_card
        intro M hM
        rcases Finset.mem_erase.mp hM with ⟨hne, hMMX⟩
        have hle : smin ≤ M := Finset.min'_le S M (hMX hMMX)
        omega
      rw [hsum, ih (S \ {smin}) (MX.erase smin) hMX' hcard', ← mul_assoc, ← pow_add, triangle_step]
      congr 1
      unfold prodMX
      have hsdiff : (S \ {smin}) \ MX.erase smin = S \ MX := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hx : x = smin
        · subst hx; simp [hsminMX]
        · simp [hx]
      rw [hsdiff]
      apply Finset.prod_congr rfl
      intro x hx
      have hle : smin ≤ x := Finset.min'_le S x (Finset.mem_sdiff.mp hx).1
      rw [cntAbove_erase_of_le hle]
    · -- Case 2: smin ∉ MX, so M1 ranges over MX
      have hdisjM : Set.PairwiseDisjoint (MX : Set ℕ) fun M1 =>
          let B := (S \ MX).filter fun x => smin < x ∧ x < M1
          B.powerset.biUnion fun A =>
            let P1 := insert smin (insert M1 A)
            (typeAParts k (S \ P1) (MX.erase M1)).image fun rest => P1 :: rest := by
        intro M1 hM1 M2 hM2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro P hP1 hP2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hP1 hP2
        rcases hP1 with ⟨A1, hA1, rest1, _, rfl⟩
        rcases hP2 with ⟨A2, hA2, rest2, _, hEq⟩
        have hPeq : insert smin (insert M1 A1) = insert smin (insert M2 A2) := (List.cons.inj hEq).1.symm
        have hsup1 : (insert smin (insert M1 A1)).sup id = M1 := by
          apply sup_insert_insert_eq (Finset.min'_le S M1 (hMX hM1))
          intro x hx; exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hA1 hx)).2.2
        have hsup2 : (insert smin (insert M2 A2)).sup id = M2 := by
          apply sup_insert_insert_eq (Finset.min'_le S M2 (hMX hM2))
          intro x hx; exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hA2 hx)).2.2
        have : M1 = M2 := by rw [← hsup1, hPeq, hsup2]
        exact hne this
      have hunfold : (typeAParts (k + 1) S MX).sum (fun P => t ^ rcbPos P) =
          MX.sum fun M1 =>
            let B := (S \ MX).filter fun x => smin < x ∧ x < M1
            B.powerset.sum fun A =>
              let P1 := insert smin (insert M1 A)
              (typeAParts k (S \ P1) (MX.erase M1)).sum fun rest => t ^ rcbPos (P1 :: rest) := by
        rw [typeAParts]
        simp only [hS, ↓reduceDIte, smin, hsminMX, ↓reduceIte]
        rw [Finset.sum_biUnion hdisjM]
        apply Finset.sum_congr rfl
        intro M1 _
        let B := (S \ MX).filter fun x => smin < x ∧ x < M1
        have hdisjA : Set.PairwiseDisjoint (B.powerset : Set (Finset ℕ)) fun A =>
            let P1 := insert smin (insert M1 A)
            (typeAParts k (S \ P1) (MX.erase M1)).image fun rest => P1 :: rest := by
          intro A1 hA1 A2 hA2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro P hP1 hP2
          simp only [Finset.mem_image] at hP1 hP2
          rcases hP1 with ⟨rest1, _, rfl⟩
          rcases hP2 with ⟨rest2, _, hEq⟩
          have hPeq : insert smin (insert M1 A1) = insert smin (insert M1 A2) :=
            (List.cons.inj hEq).1.symm
          apply hne
          ext x
          have hmem := Finset.ext_iff.mp hPeq x
          simp only [Finset.mem_insert] at hmem
          constructor
          · intro hx1
            have hxB := Finset.mem_filter.mp (Finset.mem_powerset.mp hA1 hx1)
            rcases hmem.mp (Or.inr (Or.inr hx1)) with rfl | rfl | hx2
            · omega
            · omega
            · exact hx2
          · intro hx2
            have hxB := Finset.mem_filter.mp (Finset.mem_powerset.mp hA2 hx2)
            rcases hmem.mpr (Or.inr (Or.inr hx2)) with rfl | rfl | hx1
            · omega
            · omega
            · exact hx1
        rw [Finset.sum_biUnion hdisjA]
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_image]
        intro r1 _ r2 _ hEq
        exact (List.cons.inj hEq).2
      rw [hunfold]
      have hinner : ∀ M1 ∈ MX,
          let B := (S \ MX).filter fun x => smin < x ∧ x < M1
          B.powerset.sum (fun A =>
            let P1 := insert smin (insert M1 A)
            (typeAParts k (S \ P1) (MX.erase M1)).sum fun rest => t ^ rcbPos (P1 :: rest)) =
          t ^ ((k + 1) * k / 2) * t ^ cntAbove MX M1 *
            ((S \ MX).erase smin).prod (fun x => qInt t (cntAbove MX x)) := by
        intro M1 hM1
        have hsmin_lt_M1 : smin < M1 := by
          have hle : smin ≤ M1 := Finset.min'_le S M1 (hMX hM1)
          have hne : smin ≠ M1 := fun h => hsminMX (h ▸ hM1)
          omega
        let B := (S \ MX).filter fun x => smin < x ∧ x < M1
        let C := (S \ MX).filter fun x => M1 < x
        have hBC : (S \ MX).erase smin = B ∪ C := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, B, C]
          constructor
          · rintro ⟨hnes, hxS, hxMX⟩
            have hle : smin ≤ x := Finset.min'_le S x hxS
            have hneM : x ≠ M1 := fun h => hxMX (h ▸ hM1)
            by_cases hlt : x < M1
            · left; exact ⟨⟨hxS, hxMX⟩, by omega, hlt⟩
            · right; exact ⟨⟨hxS, hxMX⟩, by omega⟩
          · rintro (⟨⟨hxS, hxMX⟩, h1, _⟩ | ⟨⟨hxS, hxMX⟩, h2⟩)
            · exact ⟨by omega, hxS, hxMX⟩
            · exact ⟨by omega, hxS, hxMX⟩
        have hBCdisj : Disjoint B C := by
          rw [Finset.disjoint_left]
          intro x hxB hxC
          have h1 := (Finset.mem_filter.mp hxB).2.2
          have h2 := (Finset.mem_filter.mp hxC).2
          omega
        have hA_term : ∀ A ∈ B.powerset,
            (typeAParts k (S \ insert smin (insert M1 A)) (MX.erase M1)).sum
              (fun rest => t ^ rcbPos (insert smin (insert M1 A) :: rest)) =
            t ^ ((k + 1) * k / 2) * t ^ cntAbove MX M1 *
              (C.prod fun x => qInt t (cntAbove MX x)) *
              ((A.prod fun x => t ^ (cntAbove MX x - 1)) *
               ((B \ A).prod fun x => qInt t (cntAbove MX x - 1))) := by
          intro A hA
          have hsubB : A ⊆ B := Finset.mem_powerset.mp hA
          let P1 := insert smin (insert M1 A)
          have hMX' : MX.erase M1 ⊆ S \ P1 := by
            intro M hM
            rcases Finset.mem_erase.mp hM with ⟨hneM, hMMX⟩
            rw [Finset.mem_sdiff]
            refine ⟨hMX hMMX, ?_⟩
            simp only [P1, Finset.mem_insert, not_or]
            refine ⟨fun h => hsminMX (h ▸ hMMX), hneM, fun hMA =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsubB hMA)).1).2 hMMX⟩
          have hcard' : (MX.erase M1).card = k := by
            have h1 := Finset.card_erase_of_mem hM1
            omega
          have hrest_sum : (typeAParts k (S \ P1) (MX.erase M1)).sum
              (fun rest => t ^ rcbPos (P1 :: rest)) =
              t ^ (P1.sum (cntAbove (MX.erase M1))) *
                (typeAParts k (S \ P1) (MX.erase M1)).sum (fun rest => t ^ rcbPos rest) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro rest hrest
            rcases typeAParts_maxes k (S \ P1) (MX.erase M1) hMX' rest hrest with ⟨hnodup, hfin⟩
            simp only [rcbPos, pow_add]
            congr 2
            apply Finset.sum_congr rfl
            intro x _
            exact filter_length_eq_cntAbove hnodup hfin x
          change (typeAParts k (S \ P1) (MX.erase M1)).sum (fun rest => t ^ rcbPos (P1 :: rest)) = _
          rw [hrest_sum, ih (S \ P1) (MX.erase M1) hMX' hcard']
          have hsmin_not : smin ∉ insert M1 A := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨by omega, fun h => by have := (Finset.mem_filter.mp (hsubB h)).2.1; omega⟩
          have hM1_not : M1 ∉ A := fun h => by
            have := (Finset.mem_filter.mp (hsubB h)).2.2; omega
          have hP1sum : P1.sum (cntAbove (MX.erase M1)) =
              k + cntAbove MX M1 + A.sum (fun x => cntAbove MX x - 1) := by
            simp only [P1, Finset.sum_insert hsmin_not, Finset.sum_insert hM1_not]
            have h1 : cntAbove (MX.erase M1) smin = k := by
              rw [← hcard']
              apply cntAbove_eq_card
              intro M hM
              have hle : smin ≤ M := Finset.min'_le S M (hMX (Finset.mem_of_mem_erase hM))
              have hne : M ≠ smin := fun h => hsminMX (h ▸ Finset.mem_of_mem_erase hM)
              omega
            have h2 : cntAbove (MX.erase M1) M1 = cntAbove MX M1 :=
              cntAbove_erase_of_le le_rfl
            have h3 : A.sum (cntAbove (MX.erase M1)) = A.sum (fun x => cntAbove MX x - 1) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxlt : x < M1 := (Finset.mem_filter.mp (hsubB hx)).2.2
              have := cntAbove_erase_of_lt hM1 hxlt
              omega
            rw [h1, h2, h3, add_assoc]
          have hprod : prodMX t (S \ P1) (MX.erase M1) =
              ((B \ A).prod fun x => qInt t (cntAbove MX x - 1)) *
              (C.prod fun x => qInt t (cntAbove MX x)) := by
            have hsdiff : (S \ P1) \ MX.erase M1 = (B \ A) ∪ C := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
                Finset.mem_filter, P1, Finset.mem_insert, B, C]
              constructor
              · rintro ⟨⟨hxS, hnotP1⟩, hnotMX'⟩
                simp only [not_or] at hnotP1
                rcases hnotP1 with ⟨hnes, hneM1, hxnotA⟩
                have hxnotMX : x ∉ MX := fun h => hnotMX' ⟨hneM1, h⟩
                have hle : smin ≤ x := Finset.min'_le S x hxS
                by_cases hlt : x < M1
                · left; exact ⟨⟨⟨hxS, hxnotMX⟩, by omega, hlt⟩, hxnotA⟩
                · right; exact ⟨⟨hxS, hxnotMX⟩, by omega⟩
              · rintro (⟨⟨⟨hxS, hxnotMX⟩, h1, h2⟩, hxnotA⟩ | ⟨⟨hxS, hxnotMX⟩, h2⟩)
                · refine ⟨⟨hxS, ?_⟩, fun h => hxnotMX h.2⟩
                  simp [show x ≠ smin by omega, show x ≠ M1 by omega, hxnotA]
                · refine ⟨⟨hxS, ?_⟩, fun h => hxnotMX h.2⟩
                  have hxnotA : x ∉ A := fun h => by
                    have := (Finset.mem_filter.mp (hsubB h)).2.2; omega
                  simp [show x ≠ smin by omega, show x ≠ M1 by omega, hxnotA]
            have hdisjBA : Disjoint (B \ A) C :=
              hBCdisj.mono_left Finset.sdiff_subset
            unfold prodMX
            rw [hsdiff, Finset.prod_union hdisjBA]
            congr 1
            · apply Finset.prod_congr rfl
              intro x hx
              have hxlt : x < M1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.2
              have := cntAbove_erase_of_lt hM1 hxlt
              congr 1; omega
            · apply Finset.prod_congr rfl
              intro x hx
              have hlt : M1 < x := (Finset.mem_filter.mp hx).2
              rw [cntAbove_erase_of_le (le_of_lt hlt)]
          rw [hP1sum, hprod, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum]
          have htri : t ^ k * t ^ (k * (k - 1) / 2) = t ^ ((k + 1) * k / 2) := by
            rw [← pow_add, triangle_step]
          calc
            t ^ k * t ^ cntAbove MX M1 * (A.prod fun x => t ^ (cntAbove MX x - 1)) *
                (t ^ (k * (k - 1) / 2) *
                  (((B \ A).prod fun x => qInt t (cntAbove MX x - 1)) *
                    (C.prod fun x => qInt t (cntAbove MX x))))
              = (t ^ k * t ^ (k * (k - 1) / 2)) * t ^ cntAbove MX M1 *
                  (C.prod fun x => qInt t (cntAbove MX x)) *
                  ((A.prod fun x => t ^ (cntAbove MX x - 1)) *
                   ((B \ A).prod fun x => qInt t (cntAbove MX x - 1))) := by ring
            _ = _ := by rw [htri]
        change B.powerset.sum (fun A =>
            (typeAParts k (S \ insert smin (insert M1 A)) (MX.erase M1)).sum
              (fun rest => t ^ rcbPos (insert smin (insert M1 A) :: rest))) = _
        rw [Finset.sum_congr rfl hA_term, ← Finset.mul_sum]
        rw [← Finset.prod_add (s := B) (f := fun x => t ^ (cntAbove MX x - 1))
              (g := fun x => qInt t (cntAbove MX x - 1))]
        have hBprod : (B.prod fun x => t ^ (cntAbove MX x - 1) + qInt t (cntAbove MX x - 1)) =
            B.prod fun x => qInt t (cntAbove MX x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have hxlt : x < M1 := (Finset.mem_filter.mp hx).2.2
          have hpos : 0 < cntAbove MX x := Finset.card_pos.mpr ⟨M1, Finset.mem_filter.mpr ⟨hM1, hxlt⟩⟩
          have hsucc : cntAbove MX x - 1 + 1 = cntAbove MX x := by omega
          rw [add_comm, ← qInt_succ, hsucc]
        rw [hBprod, hBC, Finset.prod_union hBCdisj]
        ring
      rw [Finset.sum_congr rfl hinner]
      have hfactor : (MX.sum fun M1 =>
          t ^ ((k + 1) * k / 2) * t ^ cntAbove MX M1 *
            ((S \ MX).erase smin).prod (fun x => qInt t (cntAbove MX x))) =
          t ^ ((k + 1) * k / 2) * (MX.sum fun M1 => t ^ cntAbove MX M1) *
            ((S \ MX).erase smin).prod (fun x => qInt t (cntAbove MX x)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfactor, sum_pow_cntAbove t (k + 1) MX hcard]
      have hsmin_sdiff : smin ∈ S \ MX := Finset.mem_sdiff.mpr ⟨hsminS, hsminMX⟩
      have hcnt_smin : cntAbove MX smin = k + 1 := by
        rw [← hcard]
        apply cntAbove_eq_card
        intro M hM
        have hle : smin ≤ M := Finset.min'_le S M (hMX hM)
        have hne : M ≠ smin := fun h => hsminMX (h ▸ hM)
        omega
      rw [mul_assoc, ← hcnt_smin]
      congr 1
      unfold prodMX
      rw [← Finset.mul_prod_erase (S \ MX) (fun x => qInt t (cntAbove MX x)) hsmin_sdiff]

private def minNat (b : Finset ℕ) : ℕ :=
  b.min.untopD 0

private lemma minNat_eq_min' {b : Finset ℕ} (hb : b.Nonempty) : minNat b = b.min' hb := by
  unfold minNat
  rw [← Finset.coe_min' hb]
  rfl

private def IsTypeAPart (k : ℕ) (S MX : Finset ℕ) (P : List (Finset ℕ)) : Prop :=
  P.length = k ∧
  (∀ b ∈ P, b.Nonempty) ∧
  P.Pairwise Disjoint ∧
  P.foldr (· ∪ ·) ∅ = S ∧
  P.Pairwise (fun a b => minNat a < minNat b) ∧
  (P.map fun b => b.sup id).toFinset = MX

private lemma foldr_union_eq_sdiff_insert {P1 : Finset ℕ} {rest : List (Finset ℕ)} {S : Finset ℕ}
    (hsub : P1 ⊆ S) (hrest : rest.foldr (· ∪ ·) ∅ = S \ P1) :
    P1 ∪ rest.foldr (· ∪ ·) ∅ = S := by
  rw [hrest, Finset.union_sdiff_of_subset hsub]

private lemma mem_foldr_union {P : List (Finset ℕ)} {x : ℕ} :
    x ∈ P.foldr (· ∪ ·) ∅ ↔ ∃ b ∈ P, x ∈ b := by
  induction P with
  | nil => simp
  | cons a rest ih => simp [ih]

private lemma typeAParts_sound :
    ∀ (k : ℕ) (S MX : Finset ℕ), MX ⊆ S → MX.card = k →
      ∀ P ∈ typeAParts k S MX, IsTypeAPart k S MX P := by
  intro k
  induction k with
  | zero =>
    intro S MX _ hcard P hP
    have hMX0 : MX = ∅ := Finset.card_eq_zero.mp hcard
    subst hMX0
    simp only [typeAParts] at hP
    split_ifs at hP with h
    · rw [Finset.mem_singleton.mp hP]
      simp [IsTypeAPart, h.1]
    · simp at hP
  | succ k ih =>
    intro S MX hMX hcard P hP
    rw [typeAParts] at hP
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_image] at hP
      rcases hP with ⟨M1, hM1s, A, hA, rest, hrest, rfl⟩
      let smin := S.min' hS
      have hM1 : M1 ∈ MX := by
        by_cases hs : smin ∈ MX
        · simp only [smin, hs, ↓reduceIte, Finset.mem_singleton] at hM1s; rw [hM1s]; exact hs
        · simp only [smin, hs, ↓reduceIte] at hM1s; exact hM1s
      have hsubB : A ⊆ (S \ MX).filter (fun x => smin < x ∧ x < M1) :=
        Finset.mem_powerset.mp hA
      let P1 := insert smin (insert M1 A)
      have hP1sub : P1 ⊆ S := by
        intro x hx
        simp only [P1, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxA
        · exact Finset.min'_mem S hS
        · exact hMX hM1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsubB hxA)).1).1
      have hMX' : MX.erase M1 ⊆ S \ P1 := by
        intro M hM
        rcases Finset.mem_erase.mp hM with ⟨hneM, hMMX⟩
        rw [Finset.mem_sdiff]
        refine ⟨hMX hMMX, ?_⟩
        simp only [P1, Finset.mem_insert, not_or]
        refine ⟨?_, hneM, ?_⟩
        · intro heq
          subst heq
          by_cases hs : smin ∈ MX
          · simp only [smin, hs, ↓reduceIte, Finset.mem_singleton] at hM1s
            exact hneM hM1s.symm
          · exact hs hMMX
        · intro hMA
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsubB hMA)).1).2 hMMX
      have hcard' : (MX.erase M1).card = k := by
        have := Finset.card_erase_of_mem hM1
        omega
      rcases ih (S \ P1) (MX.erase M1) hMX' hcard' rest hrest with
        ⟨hlen, hne, hdisj, hunion, hmins, hmaxes⟩
      have hP1ne : P1.Nonempty := ⟨smin, Finset.mem_insert_self smin _⟩
      have hP1min : minNat P1 = smin := by
        rw [minNat_eq_min' hP1ne]
        apply le_antisymm
        · exact Finset.min'_le P1 smin (Finset.mem_insert_self smin _)
        · rw [Finset.le_min'_iff]
          intro x hx
          exact Finset.min'_le S x (hP1sub hx)
      have hP1sup : P1.sup id = M1 := by
        apply sup_insert_insert_eq (Finset.min'_le S M1 (hMX hM1))
        intro x hx
        exact (Finset.mem_filter.mp (hsubB hx)).2.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hP1ne
        · exact hne b hb'
      · rw [List.pairwise_cons]
        refine ⟨?_, hdisj⟩
        intro b hb
        rw [Finset.disjoint_left]
        intro x hx1 hxb
        have hxrest : x ∈ rest.foldr (· ∪ ·) ∅ := mem_foldr_union.mpr ⟨b, hb, hxb⟩
        rw [hunion] at hxrest
        exact (Finset.mem_sdiff.mp hxrest).2 hx1
      · exact foldr_union_eq_sdiff_insert hP1sub hunion
      · rw [List.pairwise_cons]
        refine ⟨?_, hmins⟩
        intro b hb
        have hbne : b.Nonempty := hne b hb
        rw [hP1min, minNat_eq_min' hbne]
        have hmem : b.min' hbne ∈ rest.foldr (· ∪ ·) ∅ :=
          mem_foldr_union.mpr ⟨b, hb, Finset.min'_mem b hbne⟩
        rw [hunion] at hmem
        rcases Finset.mem_sdiff.mp hmem with ⟨hSmem, hnotP1⟩
        have hle : smin ≤ b.min' hbne := Finset.min'_le S _ hSmem
        have hne' : b.min' hbne ≠ smin := fun h => hnotP1 (h ▸ Finset.mem_insert_self smin _)
        omega
      · rw [List.map_cons, List.toFinset_cons, hP1sup, hmaxes, Finset.insert_erase hM1]
    · simp only [hS, ↓reduceDIte] at hP
      simp at hP

private lemma typeAParts_complete :
    ∀ (k : ℕ) (S MX : Finset ℕ) (P : List (Finset ℕ)),
      IsTypeAPart k S MX P → P ∈ typeAParts k S MX := by
  intro k
  induction k with
  | zero =>
    intro S MX P ⟨hlen, _, _, hunion, _, hmaxes⟩
    have hP : P = [] := List.eq_nil_of_length_eq_zero hlen
    subst hP
    simp only [List.foldr_nil] at hunion
    simp only [List.map_nil, List.toFinset_nil] at hmaxes
    simp [typeAParts, ← hunion, ← hmaxes]
  | succ k ih =>
    intro S MX P ⟨hlen, hne, hdisj, hunion, hmins, hmaxes⟩
    cases P with
    | nil => simp at hlen
    | cons P1 rest =>
      have hP1ne : P1.Nonempty := hne P1 (List.mem_cons_self ..)
      have hP1sub : P1 ⊆ S := by
        intro x hx
        rw [← hunion]
        exact Finset.mem_union_left _ hx
      have hS : S.Nonempty := hP1ne.mono hP1sub
      let smin := S.min' hS
      have hsminS : smin ∈ S := Finset.min'_mem S hS
      have hdisj_cons := List.pairwise_cons.mp hdisj
      have hmins_cons := List.pairwise_cons.mp hmins
      have hsminP1 : smin ∈ P1 := by
        rw [← hunion] at hsminS
        rcases Finset.mem_union.mp hsminS with h | h
        · exact h
        · rcases mem_foldr_union.mp h with ⟨b, hb, hxb⟩
          have hbne : b.Nonempty := hne b (List.mem_cons_of_mem _ hb)
          have hlt : minNat P1 < minNat b := hmins_cons.1 b hb
          rw [minNat_eq_min' hP1ne, minNat_eq_min' hbne] at hlt
          have h1 : smin ≤ P1.min' hP1ne := Finset.min'_le S _ (hP1sub (Finset.min'_mem P1 hP1ne))
          have h2 : b.min' hbne ≤ smin := Finset.min'_le b smin hxb
          omega
      let M1 := P1.sup id
      have hM1P1 : M1 ∈ P1 := by
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P1 hP1ne id
        change P1.sup id ∈ P1
        rw [hmax]; exact hm
      have hM1MX : M1 ∈ MX := by
        rw [← hmaxes]; simp [M1]
      have hM1_not_rest : M1 ∉ (rest.map fun b => b.sup id).toFinset := by
        intro hmem
        simp only [List.mem_toFinset, List.mem_map] at hmem
        rcases hmem with ⟨b, hb, hsup⟩
        have hbne : b.Nonempty := hne b (List.mem_cons_of_mem _ hb)
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup b hbne id
        have hmEq : m = M1 := by rw [← hsup, hmax]; rfl
        exact Finset.disjoint_left.mp (hdisj_cons.1 b hb) hM1P1 (hmEq ▸ hm)
      have hM1s : M1 ∈ if smin ∈ MX then ({smin} : Finset ℕ) else MX := by
        by_cases hs : smin ∈ MX
        · simp only [hs, ↓reduceIte, Finset.mem_singleton]
          rw [← hmaxes] at hs
          simp only [List.mem_toFinset, List.mem_map] at hs
          rcases hs with ⟨b, hb, hsup⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hsup
          · have hbne : b.Nonempty := hne b (List.mem_cons_of_mem _ hb')
            obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup b hbne id
            have hmEq : m = smin := by rw [← hsup, hmax]; rfl
            exact absurd (hmEq ▸ hm) (Finset.disjoint_left.mp (hdisj_cons.1 b hb') hsminP1)
        · simp only [hs, ↓reduceIte]; exact hM1MX
      let A := (P1.erase smin).erase M1
      have hAsub : A ⊆ (S \ MX).filter (fun x => smin < x ∧ x < M1) := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hneM1, hx'⟩
        rcases Finset.mem_erase.mp hx' with ⟨hnesmin, hxP1⟩
        rw [Finset.mem_filter, Finset.mem_sdiff]
        have hxS : x ∈ S := hP1sub hxP1
        have hle1 : smin ≤ x := Finset.min'_le S x hxS
        have hle2 : x ≤ M1 := Finset.le_sup (f := id) hxP1
        refine ⟨⟨hxS, ?_⟩, by omega, by omega⟩
        intro hxMX
        rw [← hmaxes] at hxMX
        simp only [List.mem_toFinset, List.mem_map] at hxMX
        rcases hxMX with ⟨b, hb, hsup⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hneM1 hsup.symm
        · have hbne : b.Nonempty := hne b (List.mem_cons_of_mem _ hb')
          obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup b hbne id
          have hmEq : m = x := by rw [← hsup, hmax]; rfl
          exact Finset.disjoint_left.mp (hdisj_cons.1 b hb') hxP1 (hmEq ▸ hm)
      have hP1eq : insert smin (insert M1 A) = P1 := by
        ext x
        simp only [A, Finset.mem_insert, Finset.mem_erase]
        by_cases h1 : x = smin
        · subst h1; simp [hsminP1]
        · by_cases h2 : x = M1
          · subst h2; simp [hM1P1]
          · simp [h1, h2]
      have hrest_union : rest.foldr (· ∪ ·) ∅ = S \ P1 := by
        ext x
        rw [Finset.mem_sdiff, ← hunion, List.foldr_cons, Finset.mem_union]
        constructor
        · intro hx
          refine ⟨Or.inr hx, ?_⟩
          rcases mem_foldr_union.mp hx with ⟨b, hb, hxb⟩
          intro hx1
          exact Finset.disjoint_left.mp (hdisj_cons.1 b hb) hx1 hxb
        · rintro ⟨h1 | h2, hnot⟩
          · exact absurd h1 hnot
          · exact h2
      have hrest_maxes : (rest.map fun b => b.sup id).toFinset = MX.erase M1 := by
        rw [← hmaxes, List.map_cons, List.toFinset_cons]
        exact (Finset.erase_insert hM1_not_rest).symm
      have hrest_part : IsTypeAPart k (S \ P1) (MX.erase M1) rest :=
        ⟨by simp at hlen; exact hlen,
         fun b hb => hne b (List.mem_cons_of_mem _ hb),
         hdisj_cons.2, hrest_union, hmins_cons.2, hrest_maxes⟩
      have hrest_mem : rest ∈ typeAParts k (S \ P1) (MX.erase M1) :=
        ih (S \ P1) (MX.erase M1) rest hrest_part
      rw [typeAParts]
      simp only [hS, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨M1, hM1s, A, Finset.mem_powerset.mpr hAsub, rest, ?_, by rw [hP1eq]⟩
      rw [hP1eq]
      exact hrest_mem

private def mkBlock0 (P0 : Finset ℕ) : Finset ℤ :=
  insert 0 ((P0.image fun (x : ℕ) => (x : ℤ)) ∪ (P0.image fun (x : ℕ) => -(x : ℤ)))

private def mkBlockOdd (E : Finset ℕ) (b : Finset ℕ) : Finset ℤ :=
  b.image fun x => if x ∈ E then (x : ℤ) else -(x : ℤ)

private def mkBlockEven (E : Finset ℕ) (b : Finset ℕ) : Finset ℤ :=
  b.image fun x => if x ∈ E then -(x : ℤ) else (x : ℤ)

private def mkBlocks (E : Finset ℕ) : List (Finset ℕ) → List (Finset ℤ)
  | [] => []
  | b :: rest => mkBlockOdd E b :: mkBlockEven E b :: mkBlocks E rest

private def mkPart (P0 : Finset ℕ) (P : List (Finset ℕ)) (E : Finset ℕ) : List (Finset ℤ) :=
  mkBlock0 P0 :: mkBlocks E P

private lemma mkBlocks_length (E : Finset ℕ) (P : List (Finset ℕ)) :
    (mkBlocks E P).length = 2 * P.length := by
  induction P with
  | nil => simp [mkBlocks]
  | cons b rest ih => simp [mkBlocks, ih]; omega

private lemma mkPart_length (P0 : Finset ℕ) (P : List (Finset ℕ)) (E : Finset ℕ) :
    (mkPart P0 P E).length = 2 * P.length + 1 := by
  simp [mkPart, mkBlocks_length]

private lemma mkBlocks_get_even (E : Finset ℕ) :
    ∀ (P : List (Finset ℕ)) (r : ℕ),
      (mkBlocks E P)[2 * r]? = (P[r]?).map (mkBlockOdd E) := by
  intro P
  induction P with
  | nil => intro r; simp [mkBlocks]
  | cons b rest ih =>
    intro r
    cases r with
    | zero => simp [mkBlocks]
    | succ r =>
      have h1 : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h1]
      simp only [mkBlocks, List.getElem?_cons_succ]
      exact ih r

private lemma mkBlocks_get_odd (E : Finset ℕ) :
    ∀ (P : List (Finset ℕ)) (r : ℕ),
      (mkBlocks E P)[2 * r + 1]? = (P[r]?).map (mkBlockEven E) := by
  intro P
  induction P with
  | nil => intro r; simp [mkBlocks]
  | cons b rest ih =>
    intro r
    cases r with
    | zero => simp [mkBlocks]
    | succ r =>
      have h1 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      rw [h1]
      simp only [mkBlocks, List.getElem?_cons_succ]
      exact ih r

private lemma mkPart_get_zero (P0 : Finset ℕ) (P : List (Finset ℕ)) (E : Finset ℕ) :
    (mkPart P0 P E)[0]?.getD ∅ = mkBlock0 P0 := rfl

private lemma mkPart_get_odd (P0 : Finset ℕ) (P : List (Finset ℕ)) (E : Finset ℕ) (r : ℕ) :
    (mkPart P0 P E)[2 * r + 1]?.getD ∅ = ((P[r]?).map (mkBlockOdd E)).getD ∅ := by
  simp only [mkPart, List.getElem?_cons_succ, mkBlocks_get_even]

private lemma mkPart_get_even (P0 : Finset ℕ) (P : List (Finset ℕ)) (E : Finset ℕ) (r : ℕ) :
    (mkPart P0 P E)[2 * r + 2]?.getD ∅ = ((P[r]?).map (mkBlockEven E)).getD ∅ := by
  simp only [mkPart, List.getElem?_cons_succ, mkBlocks_get_odd]

private lemma mem_mkBlock0 {P0 : Finset ℕ} {z : ℤ} :
    z ∈ mkBlock0 P0 ↔ z = 0 ∨ z.natAbs ∈ P0 := by
  simp only [mkBlock0, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · left; rfl
    · right; simpa using hx
    · right; simpa using hx
  · rintro (rfl | hz)
    · left; rfl
    · right
      rcases Int.natAbs_eq z with h | h
      · left; exact ⟨z.natAbs, hz, h.symm⟩
      · right; exact ⟨z.natAbs, hz, h.symm⟩

private lemma natAbs_mkBlock0 {P0 : Finset ℕ} (hpos : ∀ x ∈ P0, 0 < x) :
    ((mkBlock0 P0).image Int.natAbs).erase 0 = P0 := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_image, mem_mkBlock0]
  constructor
  · rintro ⟨hne, z, rfl | hz, rfl⟩
    · simp at hne
    · exact hz
  · intro hx
    exact ⟨by have := hpos x hx; omega, (x : ℤ), Or.inr (by simpa using hx), Int.natAbs_natCast x⟩

private lemma natAbs_mkBlockOdd (E b : Finset ℕ) :
    (mkBlockOdd E b).image Int.natAbs = b := by
  ext x
  simp only [mkBlockOdd, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    by_cases h : y ∈ E <;> simp [h, hy]
  · intro hx
    refine ⟨if x ∈ E then (x : ℤ) else -(x : ℤ), ⟨x, hx, rfl⟩, ?_⟩
    by_cases h : x ∈ E <;> simp [h]

private lemma natAbs_mkBlockEven (E b : Finset ℕ) :
    (mkBlockEven E b).image Int.natAbs = b := by
  ext x
  simp only [mkBlockEven, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    by_cases h : y ∈ E <;> simp [h, hy]
  · intro hx
    refine ⟨if x ∈ E then -(x : ℤ) else (x : ℤ), ⟨x, hx, rfl⟩, ?_⟩
    by_cases h : x ∈ E <;> simp [h]

private lemma sup_natAbs_mkBlockOdd (E b : Finset ℕ) :
    (mkBlockOdd E b).sup Int.natAbs = b.sup id := by
  unfold mkBlockOdd
  rw [Finset.sup_image]
  apply Finset.sup_congr rfl
  intro x _
  by_cases h : x ∈ E <;> simp [h]

private lemma sup_natAbs_mkBlockEven (E b : Finset ℕ) :
    (mkBlockEven E b).sup Int.natAbs = b.sup id := by
  unfold mkBlockEven
  rw [Finset.sup_image]
  apply Finset.sup_congr rfl
  intro x _
  by_cases h : x ∈ E <;> simp [h]

private lemma negate_mkBlock0 (P0 : Finset ℕ) :
    (mkBlock0 P0).image (fun z => -z) = mkBlock0 P0 := by
  ext z
  simp only [Finset.mem_image, mem_mkBlock0]
  constructor
  · rintro ⟨w, rfl | hw, rfl⟩
    · left; simp
    · right; simpa using hw
  · intro hz
    refine ⟨-z, ?_, neg_neg z⟩
    rcases hz with rfl | hz
    · left; simp
    · right; simpa using hz

private lemma negate_mkBlockOdd (E b : Finset ℕ) :
    (mkBlockOdd E b).image (fun z => -z) = mkBlockEven E b := by
  unfold mkBlockOdd mkBlockEven
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  by_cases h : x ∈ E <;> simp [h]

private lemma pos_mem_mkBlockOdd {E b : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    (x : ℤ) ∈ mkBlockOdd E b ↔ x ∈ b ∧ x ∈ E := by
  simp only [mkBlockOdd, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    by_cases h : y ∈ E
    · simp only [h, ↓reduceIte] at heq
      have hxy : y = x := Int.ofNat.inj heq
      subst hxy; exact ⟨hy, h⟩
    · simp only [h, ↓reduceIte] at heq
      omega
  · rintro ⟨hxb, hxE⟩
    exact ⟨x, hxb, by simp [hxE]⟩

private lemma pos_mem_mkBlockEven {E b : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    (x : ℤ) ∈ mkBlockEven E b ↔ x ∈ b ∧ x ∉ E := by
  simp only [mkBlockEven, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    by_cases h : y ∈ E
    · simp only [h, ↓reduceIte] at heq
      omega
    · simp only [h, ↓reduceIte] at heq
      have hxy : y = x := Int.ofNat.inj heq
      subst hxy; exact ⟨hy, h⟩
  · rintro ⟨hxb, hxE⟩
    exact ⟨x, hxb, by simp [hxE]⟩

private lemma neg_mem_mkBlockOdd {E b : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    -(x : ℤ) ∈ mkBlockOdd E b ↔ x ∈ b ∧ x ∉ E := by
  simp only [mkBlockOdd, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    by_cases h : y ∈ E
    · simp only [h, ↓reduceIte] at heq
      omega
    · simp only [h, ↓reduceIte] at heq
      have hxy : y = x := Int.ofNat.inj (neg_inj.mp heq)
      subst hxy; exact ⟨hy, h⟩
  · rintro ⟨hxb, hxE⟩
    exact ⟨x, hxb, by simp [hxE]⟩

private lemma neg_mem_mkBlockEven {E b : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    -(x : ℤ) ∈ mkBlockEven E b ↔ x ∈ b ∧ x ∈ E := by
  simp only [mkBlockEven, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    by_cases h : y ∈ E
    · simp only [h, ↓reduceIte] at heq
      have hxy : y = x := Int.ofNat.inj (neg_inj.mp heq)
      subst hxy; exact ⟨hy, h⟩
    · simp only [h, ↓reduceIte] at heq
      omega
  · rintro ⟨hxb, hxE⟩
    exact ⟨x, hxb, by simp [hxE]⟩

private lemma mkPart_inj {n k : ℕ} {MX1 MX2 P01 P02 E1 E2 : Finset ℕ} {P1 P2 : List (Finset ℕ)}
    (hP01 : P01 ⊆ Finset.Icc 1 n) (hP02 : P02 ⊆ Finset.Icc 1 n)
    (hP1 : IsTypeAPart k (Finset.Icc 1 n \ P01) MX1 P1)
    (hP2 : IsTypeAPart k (Finset.Icc 1 n \ P02) MX2 P2)
    (hE1 : E1 ⊆ Finset.Icc 1 n \ P01) (hE2 : E2 ⊆ Finset.Icc 1 n \ P02)
    (heq : mkPart P01 P1 E1 = mkPart P02 P2 E2) :
    MX1 = MX2 ∧ P01 = P02 ∧ P1 = P2 ∧ E1 = E2 := by
  have hB0 : mkBlock0 P01 = mkBlock0 P02 := (List.cons.inj heq).1
  have hP0eq : P01 = P02 := by
    have h1 : ∀ x ∈ P01, 0 < x := fun x hx => (Finset.mem_Icc.mp (hP01 hx)).1
    have h2 : ∀ x ∈ P02, 0 < x := fun x hx => (Finset.mem_Icc.mp (hP02 hx)).1
    rw [← natAbs_mkBlock0 h1, ← natAbs_mkBlock0 h2, hB0]
  have hPeq : P1 = P2 := by
    apply List.ext_getElem (by rw [hP1.1, hP2.1])
    intro r hr1 hr2
    have hget : (mkPart P01 P1 E1)[2 * r + 2]?.getD ∅ = (mkPart P02 P2 E2)[2 * r + 2]?.getD ∅ := by
      rw [heq]
    rw [mkPart_get_even, mkPart_get_even, List.getElem?_eq_getElem hr1,
      List.getElem?_eq_getElem hr2] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    rw [← natAbs_mkBlockEven E1 P1[r], ← natAbs_mkBlockEven E2 P2[r], hget]
  have hMXeq : MX1 = MX2 := by
    rw [← hP1.2.2.2.2.2, ← hP2.2.2.2.2.2, hPeq]
  have hEeq : E1 = E2 := by
    ext x
    by_cases hxU : x ∈ Finset.Icc 1 n \ P01
    · have hxpos : 0 < x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
      rw [← hP1.2.2.2.1] at hxU
      rcases mem_foldr_union.mp hxU with ⟨b, hb, hxb⟩
      rcases List.getElem_of_mem hb with ⟨r, hr, rfl⟩
      have hget : (mkPart P01 P1 E1)[2 * r + 1]?.getD ∅ = (mkPart P02 P2 E2)[2 * r + 1]?.getD ∅ := by
        rw [heq]
      rw [mkPart_get_odd, mkPart_get_odd, List.getElem?_eq_getElem hr,
        List.getElem?_eq_getElem (hPeq ▸ hr)] at hget
      simp only [Option.map_some, Option.getD_some] at hget
      have hiff : (x : ℤ) ∈ mkBlockOdd E1 P1[r] ↔ (x : ℤ) ∈ mkBlockOdd E2 (P2[r]'(hPeq ▸ hr)) := by rw [hget]
      rw [pos_mem_mkBlockOdd hxpos, pos_mem_mkBlockOdd hxpos] at hiff
      have hxb2 : x ∈ P2[r]'(hPeq ▸ hr) := by simpa [hPeq] using hxb
      exact ⟨fun h => (hiff.mp ⟨hxb, h⟩).2, fun h => (hiff.mpr ⟨hxb2, h⟩).2⟩
    · have hx1 : x ∉ E1 := fun h => hxU (hE1 h)
      have hx2 : x ∉ E2 := fun h => hxU (hP0eq ▸ hE2 h)
      simp [hx1, hx2]
  exact ⟨hMXeq, hP0eq, hPeq, hEeq⟩

private def allParts (n k : ℕ) : Finset (List (Finset ℤ)) :=
  let U := Finset.Icc 1 n
  (U.powersetCard k).biUnion fun MX =>
    (U \ MX).powerset.biUnion fun P0 =>
      (typeAParts k (U \ P0) MX).biUnion fun P =>
        let mins := (P.map minNat).toFinset
        ((U \ P0) \ mins).powerset.image fun E =>
          mkPart P0 P E

private lemma mem_letters_iff (n : ℕ) (z : ℤ) :
    z ∈ (Finset.univ : Finset (Fin (2 * n + 1))).image (fun i => (i.val : ℤ) - (n : ℤ)) ↔
      -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < 2 * n + 1 := i.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(z + n).toNat, by omega⟩, ?_⟩
    dsimp only; omega

private lemma signedLetter_inj (n : ℕ) :
    Function.Injective (fun (i : Fin (2 * n + 1)) => (i.val : ℤ) - (n : ℤ)) := by
  intro i1 i2 h
  apply Fin.ext
  dsimp only at h; omega

private lemma card_filter_range_eq_list_filter_length (P : List (Finset ℕ)) (x : ℕ) :
    ((Finset.range P.length).filter fun s => x < (P[s]?.getD ∅).sup id).card =
      (P.filter fun b => x < b.sup id).length := by
  induction P with
  | nil => simp
  | cons b tl ihr =>
    simp only [List.length_cons, List.filter_cons]
    have hsplit : (Finset.range (tl.length + 1)).filter (fun s =>
        x < ((b :: tl)[s]?.getD ∅).sup id) =
        (if x < b.sup id then {0} else ∅) ∪
        ((Finset.range tl.length).filter (fun s => x < (tl[s]?.getD ∅).sup id)).image (· + 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases s with
      | zero => split_ifs with h <;> simp [h]
      | succ s => split_ifs with h <;> simp
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), ihr]
      by_cases h : x < b.sup id
      · simp [h, add_comm]
      · simp [h]
    · split_ifs <;> simp

private lemma rcbPos_eq_sum_range :
    ∀ (P : List (Finset ℕ)),
      rcbPos P = (Finset.range P.length).sum fun r =>
        (P[r]?.getD ∅).sum fun x =>
          ((Finset.Ioo r P.length).filter fun s => x < (P[s]?.getD ∅).sup id).card := by
  intro P
  induction P with
  | nil => simp [rcbPos]
  | cons P1 rest ih =>
    simp only [rcbPos, List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · rw [ih]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro x _
      symm
      apply Finset.card_bij (fun s _ => s - 1)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hs ⊢
        rcases hs with ⟨⟨h1, h2⟩, hx⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hs' : s = (s - 1) + 1 := by omega
        rw [hs'] at hx
        simpa using hx
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hs1 hs2
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hs
        refine ⟨s + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, by omega⟩, by simpa using hs.2⟩
    · apply Finset.sum_congr rfl
      intro x _
      rw [← card_filter_range_eq_list_filter_length rest x]
      symm
      apply Finset.card_bij (fun s _ => s - 1)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hs ⊢
        rcases hs with ⟨⟨h0, hlt⟩, hx⟩
        refine ⟨by omega, ?_⟩
        have hs' : s = (s - 1) + 1 := by omega
        rw [hs'] at hx
        simpa using hx
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hs1 hs2
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        refine ⟨s + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, by omega⟩, by simpa using hs.2⟩

private lemma sum_foldr_union {P : List (Finset ℕ)} (hdisj : P.Pairwise Disjoint) (f : ℕ → ℕ) :
    (P.foldr (· ∪ ·) ∅).sum f = (Finset.range P.length).sum fun r => (P[r]?.getD ∅).sum f := by
  induction P with
  | nil => simp
  | cons b rest ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hbd, hrest⟩
    have hdisj_union : Disjoint b (rest.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxb hxr
      rcases mem_foldr_union.mp hxr with ⟨c, hc, hxc⟩
      exact Finset.disjoint_left.mp (hbd c hc) hxb hxc
    simp only [List.foldr_cons, List.length_cons, Finset.sum_range_succ']
    rw [Finset.sum_union hdisj_union, ih hrest, add_comm]
    simp

private lemma mkPart_mem_unique {n k : ℕ} {P0 MX E : Finset ℕ} {P : List (Finset ℕ)}
    (_hP0 : P0 ⊆ Finset.Icc 1 n)
    (hP : IsTypeAPart k (Finset.Icc 1 n \ P0) MX P)
    {z : ℤ} (hz : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)) :
    ∃! j, j < 2 * k + 1 ∧ z ∈ (mkPart P0 P E)[j]?.getD ∅ := by
  have hdisj_idx : ∀ {r1 r2 : ℕ} (h1 : r1 < P.length) (h2 : r2 < P.length),
      r1 ≠ r2 → Disjoint P[r1] P[r2] := by
    intro r1 r2 h1 h2 hne
    have hpw := List.pairwise_iff_getElem.mp hP.2.2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw r1 r2 h1 h2 hlt
    · exact (hpw r2 r1 h2 h1 hgt).symm
  have hblock_natAbs : ∀ {r : ℕ} (hr : r < k) (w : ℤ),
      (w ∈ (mkPart P0 P E)[2 * r + 1]?.getD ∅ ∨ w ∈ (mkPart P0 P E)[2 * r + 2]?.getD ∅) →
      w.natAbs ∈ P[r]'(hP.1.symm ▸ hr) := by
    intro r hr w hw
    have hr' : r < P.length := hP.1.symm ▸ hr
    rw [mkPart_get_odd, mkPart_get_even, List.getElem?_eq_getElem hr'] at hw
    simp only [Option.map_some, Option.getD_some] at hw
    rcases hw with hw | hw
    · have : w.natAbs ∈ (mkBlockOdd E P[r]).image Int.natAbs := Finset.mem_image_of_mem _ hw
      rwa [natAbs_mkBlockOdd] at this
    · have : w.natAbs ∈ (mkBlockEven E P[r]).image Int.natAbs := Finset.mem_image_of_mem _ hw
      rwa [natAbs_mkBlockEven] at this
  have hblock_not0 : ∀ {r : ℕ} (hr : r < k),
      (0 : ℤ) ∉ (mkPart P0 P E)[2 * r + 1]?.getD ∅ ∧
      (0 : ℤ) ∉ (mkPart P0 P E)[2 * r + 2]?.getD ∅ := by
    intro r hr
    have hr' : r < P.length := hP.1.symm ▸ hr
    have h0not : (0 : ℕ) ∉ P[r]'hr' := by
      intro h0
      have hmem : 0 ∈ P.foldr (· ∪ ·) ∅ := mem_foldr_union.mpr ⟨P[r]'hr', List.getElem_mem hr', h0⟩
      rw [hP.2.2.2.1] at hmem
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).1
      omega
    exact ⟨fun h => h0not (by simpa using hblock_natAbs hr 0 (Or.inl h)),
           fun h => h0not (by simpa using hblock_natAbs hr 0 (Or.inr h))⟩
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, ⟨by omega, by simp [mkPart_get_zero, mkBlock0]⟩, ?_⟩
    intro j ⟨hj, hzj⟩
    by_contra hj0
    rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hjeq : j = 2 * r + 1 := by omega
      subst hjeq
      exact (hblock_not0 (by omega)).1 hzj
    · have hjeq : j = 2 * r + 2 := by omega
      subst hjeq
      exact (hblock_not0 (by omega)).2 hzj
  · have hxpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hxU : z.natAbs ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]; omega
    by_cases hxP0 : z.natAbs ∈ P0
    · refine ⟨0, ⟨by omega, by rw [mkPart_get_zero, mem_mkBlock0]; exact Or.inr hxP0⟩, ?_⟩
      intro j ⟨hj, hzj⟩
      by_contra hj0
      have hnot : z.natAbs ∉ P.foldr (· ∪ ·) ∅ := by
        rw [hP.2.2.2.1]; simp [hxP0]
      rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hjeq : j = 2 * r + 1 := by omega
        subst hjeq
        have hrk : r < k := by omega
        exact hnot (mem_foldr_union.mpr ⟨P[r]'(hP.1.symm ▸ hrk),
          List.getElem_mem _, hblock_natAbs hrk z (Or.inl hzj)⟩)
      · have hjeq : j = 2 * r + 2 := by omega
        subst hjeq
        have hrk : r < k := by omega
        exact hnot (mem_foldr_union.mpr ⟨P[r]'(hP.1.symm ▸ hrk),
          List.getElem_mem _, hblock_natAbs hrk z (Or.inr hzj)⟩)
    · have hxS : z.natAbs ∈ P.foldr (· ∪ ·) ∅ := by
        rw [hP.2.2.2.1]; exact Finset.mem_sdiff.mpr ⟨hxU, hxP0⟩
      rcases mem_foldr_union.mp hxS with ⟨b, hb, hxb⟩
      rcases List.getElem_of_mem hb with ⟨r, hr, rfl⟩
      have hrk : r < k := hP.1 ▸ hr
      have hnotB0 : z ∉ (mkPart P0 P E)[0]?.getD ∅ := by
        rw [mkPart_get_zero, mem_mkBlock0]; tauto
      have huniq_r : ∀ j, j < 2 * k + 1 → z ∈ (mkPart P0 P E)[j]?.getD ∅ →
          j = 2 * r + 1 ∨ j = 2 * r + 2 := by
        intro j hj hzj
        have hj0 : j ≠ 0 := fun h => hnotB0 (h ▸ hzj)
        rcases Nat.even_or_odd (j - 1) with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hjeq : j = 2 * s + 1 := by omega
          subst hjeq
          have hsk : s < k := by omega
          have hxs : z.natAbs ∈ P[s]'(hP.1.symm ▸ hsk) := hblock_natAbs hsk z (Or.inl hzj)
          have hrs : s = r := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_idx (hP.1.symm ▸ hsk) hr hne) hxs hxb
          left; omega
        · have hjeq : j = 2 * s + 2 := by omega
          subst hjeq
          have hsk : s < k := by omega
          have hxs : z.natAbs ∈ P[s]'(hP.1.symm ▸ hsk) := hblock_natAbs hsk z (Or.inr hzj)
          have hrs : s = r := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_idx (hP.1.symm ▸ hsk) hr hne) hxs hxb
          right; omega
      rcases Int.natAbs_eq z with hzeq | hzeq
      · by_cases hxE : z.natAbs ∈ E
        · refine ⟨2 * r + 1, ⟨by omega, ?_⟩, ?_⟩
          · rw [mkPart_get_odd, List.getElem?_eq_getElem hr]
            simp only [Option.map_some, Option.getD_some]
            rw [hzeq, pos_mem_mkBlockOdd hxpos]; exact ⟨hxb, hxE⟩
          · intro j ⟨hj, hzj⟩
            rcases huniq_r j hj hzj with rfl | rfl
            · rfl
            · rw [mkPart_get_even, List.getElem?_eq_getElem hr] at hzj
              simp only [Option.map_some, Option.getD_some] at hzj
              rw [hzeq, pos_mem_mkBlockEven hxpos] at hzj
              exact absurd hxE hzj.2
        · refine ⟨2 * r + 2, ⟨by omega, ?_⟩, ?_⟩
          · rw [mkPart_get_even, List.getElem?_eq_getElem hr]
            simp only [Option.map_some, Option.getD_some]
            rw [hzeq, pos_mem_mkBlockEven hxpos]; exact ⟨hxb, hxE⟩
          · intro j ⟨hj, hzj⟩
            rcases huniq_r j hj hzj with rfl | rfl
            · rw [mkPart_get_odd, List.getElem?_eq_getElem hr] at hzj
              simp only [Option.map_some, Option.getD_some] at hzj
              rw [hzeq, pos_mem_mkBlockOdd hxpos] at hzj
              exact absurd hzj.2 hxE
            · rfl
      · by_cases hxE : z.natAbs ∈ E
        · refine ⟨2 * r + 2, ⟨by omega, ?_⟩, ?_⟩
          · rw [mkPart_get_even, List.getElem?_eq_getElem hr]
            simp only [Option.map_some, Option.getD_some]
            rw [hzeq, neg_mem_mkBlockEven hxpos]; exact ⟨hxb, hxE⟩
          · intro j ⟨hj, hzj⟩
            rcases huniq_r j hj hzj with rfl | rfl
            · rw [mkPart_get_odd, List.getElem?_eq_getElem hr] at hzj
              simp only [Option.map_some, Option.getD_some] at hzj
              rw [hzeq, neg_mem_mkBlockOdd hxpos] at hzj
              exact absurd hxE hzj.2
            · rfl
        · refine ⟨2 * r + 1, ⟨by omega, ?_⟩, ?_⟩
          · rw [mkPart_get_odd, List.getElem?_eq_getElem hr]
            simp only [Option.map_some, Option.getD_some]
            rw [hzeq, neg_mem_mkBlockOdd hxpos]; exact ⟨hxb, hxE⟩
          · intro j ⟨hj, hzj⟩
            rcases huniq_r j hj hzj with rfl | rfl
            · rfl
            · rw [mkPart_get_even, List.getElem?_eq_getElem hr] at hzj
              simp only [Option.map_some, Option.getD_some] at hzj
              rw [hzeq, neg_mem_mkBlockEven hxpos] at hzj
              exact absurd hzj.2 hxE

private lemma rcb_mkPart {n k : ℕ} {P0 MX E : Finset ℕ} {P : List (Finset ℕ)}
    (hP0 : P0 ⊆ Finset.Icc 1 n)
    (hP : IsTypeAPart k (Finset.Icc 1 n \ P0) MX P)
    (hE : E ⊆ Finset.Icc 1 n \ P0) :
    let letters := (Finset.univ : Finset (Fin (2 * n + 1))).image fun i => (i.val : ℤ) - (n : ℤ)
    let block := fun (part : List (Finset ℤ)) (j : ℕ) => part[j]?.getD ∅
    let maxAbs := fun (s : Finset ℤ) => s.sup Int.natAbs
    ((letters.product (Finset.range (2 * k + 1))).filter fun p =>
      (∃ i ∈ Finset.range p.2, p.1 ∈ block (mkPart P0 P E) i) ∧
      0 < p.1 ∧ p.1 ≤ (maxAbs (block (mkPart P0 P E) p.2) : ℤ)).card =
    E.card + 2 * P0.sum (cntAbove MX) + 2 * rcbPos P := by
  intro letters block maxAbs
  let U := Finset.Icc 1 n
  let part := mkPart P0 P E
  let pred : ℕ → ℕ → Prop := fun x j =>
    (∃ i ∈ Finset.range j, (x : ℤ) ∈ block part i) ∧ x ≤ maxAbs (block part j)
  have hcard_eq : ((letters.product (Finset.range (2 * k + 1))).filter fun p =>
      (∃ i ∈ Finset.range p.2, p.1 ∈ block part i) ∧
      0 < p.1 ∧ p.1 ≤ (maxAbs (block part p.2) : ℤ)).card =
      U.sum fun x => ((Finset.range (2 * k + 1)).filter (pred x)).card := by
    have hset : ((letters.product (Finset.range (2 * k + 1))).filter fun p =>
        (∃ i ∈ Finset.range p.2, p.1 ∈ block part i) ∧
        0 < p.1 ∧ p.1 ≤ (maxAbs (block part p.2) : ℤ)) =
        U.biUnion fun x => ((Finset.range (2 * k + 1)).filter (pred x)).image fun j => ((x : ℤ), j) := by
      ext ⟨z, j⟩
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      rw [show z ∈ letters ↔ -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) from mem_letters_iff n z]
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, U, pred]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hj⟩, hex, hzpos, hle⟩
        refine ⟨z.natAbs, ⟨by omega, by omega⟩, j, ⟨hj, ?_, ?_⟩, ?_⟩
        · have hzEq : (z.natAbs : ℤ) = z := by omega
          rwa [hzEq]
        · omega
        · exact Prod.ext (by omega) rfl
      · rintro ⟨x, ⟨hx1, hx2⟩, j', ⟨hj', hex, hle⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, hj'⟩, hex, by omega, by omega⟩
    rw [hset, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => (Prod.mk.inj h).2)]
    · intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (Int.ofNat.inj (Prod.mk.inj heq).1).symm
  rw [hcard_eq]
  have hU_split : U = P0 ∪ (U \ P0) := (Finset.union_sdiff_of_subset hP0).symm
  have hP0_disj : Disjoint P0 (U \ P0) := Finset.disjoint_sdiff
  rw [hU_split, Finset.sum_union hP0_disj]
  -- Helper: count of j in range (2*k+1) with lower < j and x <= maxAbs (block part j)
  have hcount_even : ∀ (x : ℕ) (m : ℕ), m ≤ k →
      ((Finset.range (2 * k + 1)).filter fun j => 2 * m < j ∧ x ≤ maxAbs (block part j)).card =
      2 * ((Finset.Ico m k).filter fun s => x ≤ (P[s]?.getD ∅).sup id).card := by
    intro x m _
    let S := (Finset.Ico m k).filter fun s => x ≤ (P[s]?.getD ∅).sup id
    have hset : ((Finset.range (2 * k + 1)).filter fun j => 2 * m < j ∧ x ≤ maxAbs (block part j)) =
        (S.image fun s => 2 * s + 1) ∪ (S.image fun s => 2 * s + 2) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ico, S]
      constructor
      · rintro ⟨hj, hgt, hle⟩
        rcases Nat.even_or_odd (j - 1) with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hjeq : j = 2 * s + 1 := by omega
          have hsk : s < k := by omega
          have hsP : s < P.length := hP.1.symm ▸ hsk
          have hmax : maxAbs (block part (2 * s + 1)) = (P[s]?.getD ∅).sup id := by
            simp only [maxAbs, block, part, mkPart_get_odd, List.getElem?_eq_getElem hsP,
              Option.map_some, Option.getD_some, sup_natAbs_mkBlockOdd]
          left; refine ⟨s, ⟨⟨by omega, hsk⟩, ?_⟩, hjeq.symm⟩
          rw [hjeq, hmax] at hle; exact hle
        · have hjeq : j = 2 * s + 2 := by omega
          have hsk : s < k := by omega
          have hsP : s < P.length := hP.1.symm ▸ hsk
          have hmax : maxAbs (block part (2 * s + 2)) = (P[s]?.getD ∅).sup id := by
            simp only [maxAbs, block, part, mkPart_get_even, List.getElem?_eq_getElem hsP,
              Option.map_some, Option.getD_some, sup_natAbs_mkBlockEven]
          right; refine ⟨s, ⟨⟨by omega, hsk⟩, ?_⟩, hjeq.symm⟩
          rw [hjeq, hmax] at hle; exact hle
      · rintro (⟨s, ⟨⟨hm, hsk⟩, hle⟩, rfl⟩ | ⟨s, ⟨⟨hm, hsk⟩, hle⟩, rfl⟩)
        · have hsP : s < P.length := hP.1.symm ▸ hsk
          have hmax : maxAbs (block part (2 * s + 1)) = (P[s]?.getD ∅).sup id := by
            simp only [maxAbs, block, part, mkPart_get_odd, List.getElem?_eq_getElem hsP,
              Option.map_some, Option.getD_some, sup_natAbs_mkBlockOdd]
          exact ⟨by omega, by omega, by rw [hmax]; exact hle⟩
        · have hsP : s < P.length := hP.1.symm ▸ hsk
          have hmax : maxAbs (block part (2 * s + 2)) = (P[s]?.getD ∅).sup id := by
            simp only [maxAbs, block, part, mkPart_get_even, List.getElem?_eq_getElem hsP,
              Option.map_some, Option.getD_some, sup_natAbs_mkBlockEven]
          exact ⟨by omega, by omega, by rw [hmax]; exact hle⟩
    rw [hset, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
          Finset.card_image_of_injective _ (fun _ _ h => by omega), two_mul]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_image] at hj1 hj2
      rcases hj1 with ⟨s1, _, rfl⟩
      rcases hj2 with ⟨s2, _, heq⟩
      omega
  -- Part 1: sum over x ∈ P0
  have hP0_sum : P0.sum (fun x => ((Finset.range (2 * k + 1)).filter (pred x)).card) =
      2 * P0.sum (cntAbove MX) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hxP0
    have hxU : x ∈ U := hP0 hxP0
    have hxIcc := Finset.mem_Icc.mp hxU
    have hx_in_0 : (x : ℤ) ∈ block part 0 := by
      simp only [block, part, mkPart_get_zero, mem_mkBlock0]
      right; simpa using hxP0
    have huniq := mkPart_mem_unique (E := E) hP0 hP (z := (x : ℤ)) ⟨by omega, by omega⟩
    have hpred : ∀ j ∈ Finset.range (2 * k + 1),
        pred x j ↔ 2 * 0 < j ∧ x ≤ maxAbs (block part j) := by
      intro j hj
      simp only [pred, Finset.mem_range] at hj ⊢
      constructor
      · rintro ⟨⟨i, hi, hxi⟩, hle⟩
        have hi0 : i = 0 := huniq.unique ⟨by omega, hxi⟩ ⟨by omega, hx_in_0⟩
        exact ⟨by omega, hle⟩
      · rintro ⟨hj0, hle⟩
        exact ⟨⟨0, by omega, hx_in_0⟩, hle⟩
    rw [Finset.filter_congr hpred, hcount_even x 0 (Nat.zero_le k)]
    congr 1
    have hcard_Ico : ((Finset.Ico 0 k).filter fun s => x ≤ (P[s]?.getD ∅).sup id).card =
        ((Finset.range k).filter fun s => x < (P[s]?.getD ∅).sup id).card := by
      have hIco : Finset.Ico 0 k = Finset.range k := by ext s; simp
      rw [hIco]
      congr 1
      apply Finset.filter_congr
      intro s hs
      have hsk : s < P.length := hP.1.symm ▸ Finset.mem_range.mp hs
      have hne : P[s].Nonempty := hP.2.1 P[s] (List.getElem_mem hsk)
      have hsup_mem : (P[s]?.getD ∅).sup id ∈ P[s] := by
        simp only [List.getElem?_eq_getElem hsk, Option.getD_some]
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P[s] hne id
        rw [hmax]; exact hm
      have hne_x : (P[s]?.getD ∅).sup id ≠ x := by
        intro heq
        have hmem : x ∈ P.foldr (· ∪ ·) ∅ :=
          mem_foldr_union.mpr ⟨P[s], List.getElem_mem hsk, heq ▸ hsup_mem⟩
        rw [hP.2.2.2.1] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 hxP0
      omega
    rw [hcard_Ico]
    have hnodup : (P.map fun b => b.sup id).Nodup := by
      have hmem : P ∈ typeAParts k (U \ P0) MX := typeAParts_complete k (U \ P0) MX P hP
      have hMXsub : MX ⊆ U \ P0 := by
        intro M hM
        rw [← hP.2.2.2.2.2] at hM
        simp only [List.mem_toFinset, List.mem_map] at hM
        rcases hM with ⟨b, hb, rfl⟩
        have hbne : b.Nonempty := hP.2.1 b hb
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup b hbne id
        have hmS : m ∈ P.foldr (· ∪ ·) ∅ := mem_foldr_union.mpr ⟨b, hb, hm⟩
        rw [hP.2.2.2.1] at hmS
        rw [hmax]; exact hmS
      exact (typeAParts_maxes k (U \ P0) MX hMXsub P hmem).1
    rw [← filter_length_eq_cntAbove hnodup hP.2.2.2.2.2 x]
    rw [← hP.1]
    exact card_filter_range_eq_list_filter_length P x
  -- Part 2: sum over x ∈ U  P0
  have hS_sum : (U \ P0).sum (fun x => ((Finset.range (2 * k + 1)).filter (pred x)).card) =
      E.card + 2 * rcbPos P := by
    rw [← hP.2.2.2.1, sum_foldr_union hP.2.2.1, rcbPos_eq_sum_range, Finset.mul_sum]
    have hE_eq : E.card = (Finset.range P.length).sum fun r =>
        (P[r]?.getD ∅).sum fun x => if x ∈ E then 1 else 0 := by
      have h1 : E.card = (U \ P0).sum fun x => if x ∈ E then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE]
        simp
      rw [h1, ← hP.2.2.2.1, sum_foldr_union hP.2.2.1]
    rw [hE_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hrP : r < P.length := Finset.mem_range.mp hr
    have hrk : r < k := hP.1 ▸ hrP
    apply Finset.sum_congr rfl
    intro x hx
    simp only [List.getElem?_eq_getElem hrP, Option.getD_some] at hx
    have hxS : x ∈ U \ P0 := by
      rw [← hP.2.2.2.1]; exact mem_foldr_union.mpr ⟨P[r], List.getElem_mem hrP, hx⟩
    have hxU := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxS).1
    have hxpos : 0 < x := hxU.1
    have huniq := mkPart_mem_unique (E := E) hP0 hP (z := (x : ℤ)) ⟨by omega, by omega⟩
    have hIoo_eq : ((Finset.Ico (r + 1) k).filter fun s => x ≤ (P[s]?.getD ∅).sup id).card =
        ((Finset.Ioo r P.length).filter fun s => x < (P[s]?.getD ∅).sup id).card := by
      have hset : Finset.Ico (r + 1) k = Finset.Ioo r P.length := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_Ioo, hP.1]; omega
      rw [hset]
      congr 1
      apply Finset.filter_congr
      intro s hs
      have hlt_rs : r < s := (Finset.mem_Ioo.mp hs).1
      have hsP : s < P.length := (Finset.mem_Ioo.mp hs).2
      have hne : P[s].Nonempty := hP.2.1 P[s] (List.getElem_mem hsP)
      have hsup_mem : (P[s]?.getD ∅).sup id ∈ P[s] := by
        simp only [List.getElem?_eq_getElem hsP, Option.getD_some]
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P[s] hne id
        rw [hmax]; exact hm
      have hdisj_rs : Disjoint P[r] P[s] :=
        List.pairwise_iff_getElem.mp hP.2.2.1 r s hrP hsP hlt_rs
      have hne_x : (P[s]?.getD ∅).sup id ≠ x := fun heq =>
        Finset.disjoint_left.mp hdisj_rs hx (heq ▸ hsup_mem)
      omega
    by_cases hxE : x ∈ E
    · have hx_in : (x : ℤ) ∈ block part (2 * r + 1) := by
        simp only [block, part, mkPart_get_odd, List.getElem?_eq_getElem hrP,
          Option.map_some, Option.getD_some, pos_mem_mkBlockOdd hxpos]
        exact ⟨hx, hxE⟩
      have hpred : ∀ j ∈ Finset.range (2 * k + 1),
          pred x j ↔ (j = 2 * r + 2 ∨ (2 * (r + 1) < j ∧ x ≤ maxAbs (block part j))) := by
        intro j hj
        simp only [pred, Finset.mem_range] at hj ⊢
        constructor
        · rintro ⟨⟨i, hi, hxi⟩, hle⟩
          have hiEq : i = 2 * r + 1 := huniq.unique ⟨by omega, hxi⟩ ⟨by omega, hx_in⟩
          by_cases hj2 : j = 2 * r + 2
          · left; exact hj2
          · right; exact ⟨by omega, hle⟩
        · rintro (rfl | ⟨hgt, hle⟩)
          · refine ⟨⟨2 * r + 1, by omega, hx_in⟩, ?_⟩
            simp only [maxAbs, block, part, mkPart_get_even, List.getElem?_eq_getElem hrP,
              Option.map_some, Option.getD_some, sup_natAbs_mkBlockEven]
            exact Finset.le_sup (f := id) hx
          · exact ⟨⟨2 * r + 1, by omega, hx_in⟩, hle⟩
      rw [Finset.filter_congr hpred]
      have hsplit : ((Finset.range (2 * k + 1)).filter fun j =>
            j = 2 * r + 2 ∨ (2 * (r + 1) < j ∧ x ≤ maxAbs (block part j))) =
          insert (2 * r + 2) ((Finset.range (2 * k + 1)).filter fun j =>
            2 * (r + 1) < j ∧ x ≤ maxAbs (block part j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ⟨hj, rfl | h2⟩
          · left; rfl
          · right; exact ⟨hj, h2⟩
        · rintro (rfl | ⟨hj, h2⟩)
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨hj, Or.inr h2⟩
      have hnotmem : 2 * r + 2 ∉ (Finset.range (2 * k + 1)).filter fun j =>
          2 * (r + 1) < j ∧ x ≤ maxAbs (block part j) := by
        simp only [Finset.mem_filter]; omega
      rw [hsplit, Finset.card_insert_of_notMem hnotmem, hcount_even x (r + 1) (by omega), hIoo_eq]
      simp [hxE, add_comm]
    · have hx_in : (x : ℤ) ∈ block part (2 * r + 2) := by
        simp only [block, part, mkPart_get_even, List.getElem?_eq_getElem hrP,
          Option.map_some, Option.getD_some, pos_mem_mkBlockEven hxpos]
        exact ⟨hx, hxE⟩
      have hpred : ∀ j ∈ Finset.range (2 * k + 1),
          pred x j ↔ 2 * (r + 1) < j ∧ x ≤ maxAbs (block part j) := by
        intro j hj
        simp only [pred, Finset.mem_range] at hj ⊢
        constructor
        · rintro ⟨⟨i, hi, hxi⟩, hle⟩
          have hiEq : i = 2 * r + 2 := huniq.unique ⟨by omega, hxi⟩ ⟨by omega, hx_in⟩
          exact ⟨by omega, hle⟩
        · rintro ⟨hgt, hle⟩
          exact ⟨⟨2 * r + 2, by omega, hx_in⟩, hle⟩
      rw [Finset.filter_congr hpred, hcount_even x (r + 1) (by omega), hIoo_eq]
      simp [hxE]
  rw [hP0_sum, hS_sum]
  omega

private lemma partitions_eq_allParts (n k : ℕ) :
    let blockIndices := Finset.range (2 * k + 1)
    let signedIndices := (Finset.univ : Finset (Fin (2 * n + 1)))
    let signedLetter := fun (i : Fin (2 * n + 1)) => (i.val : ℤ) - (n : ℤ)
    let block := fun (partition : List (Finset ℤ)) (j : ℕ) => partition[j]?.getD ∅
    let minAbs := fun (s : Finset ℤ) => (s.image Int.natAbs).min.untopD 0
    let negate := fun (s : Finset ℤ) => s.image fun z => -z
    let standard := fun (partition : List (Finset ℤ)) =>
      (∀ j ∈ blockIndices, (block partition j).Nonempty) ∧
      0 ∈ block partition 0 ∧ negate (block partition 0) = block partition 0 ∧
      (∀ r ∈ Finset.range k,
        block partition (2 * r + 2) = negate (block partition (2 * r + 1))) ∧
      (∀ r ∈ Finset.range k,
        (minAbs (block partition (2 * r + 2)) : ℤ) ∈ block partition (2 * r + 2)) ∧
      (∀ r ∈ Finset.range (k + 1), ∀ t ∈ Finset.range (k + 1), r < t →
        minAbs (block partition (2 * r)) < minAbs (block partition (2 * t)))
    let labelings := (Finset.univ : Finset (Fin (2 * n + 1) → Fin (2 * k + 1)))
    let partitions := (labelings.image fun label =>
      (List.range (2 * k + 1)).map fun j =>
        (signedIndices.filter fun i => (label i).val = j).image signedLetter).filter standard
    partitions = allParts n k := by
  classical
  intro blockIndices signedIndices signedLetter block minAbs negate standard labelings partitions
  let U := Finset.Icc 1 n
  ext part
  constructor
  · -- part ∈ partitions → part ∈ allParts n k
    intro hpart
    simp only [partitions, Finset.mem_filter, Finset.mem_image, labelings, Finset.mem_univ,
      true_and] at hpart
    rcases hpart with ⟨⟨label, rfl⟩, hstd⟩
    rcases hstd with ⟨hne, h0in, hneg0, hnegpair, hminpos, hminlt⟩
    let B : ℕ → Finset ℤ := fun j =>
      (signedIndices.filter fun i => (label i).val = j).image signedLetter
    have hblock : ∀ j < 2 * k + 1, block ((List.range (2 * k + 1)).map B) j = B j := by
      intro j hj
      simp only [block, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    have hBdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (B j1) (B j2) := by
      intro j1 j2 hj
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [B, Finset.mem_image, Finset.mem_filter, signedIndices, Finset.mem_univ,
        true_and] at hz1 hz2
      rcases hz1 with ⟨i1, h1, rfl⟩
      rcases hz2 with ⟨i2, h2, heq⟩
      have hi : i1 = i2 := signedLetter_inj n heq.symm
      subst hi; exact hj (h1.symm.trans h2)
    have hBcover : ∀ z : ℤ, -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) → ∃ j < 2 * k + 1, z ∈ B j := by
      intro z hz
      have hzmem : z ∈ signedIndices.image signedLetter := (mem_letters_iff n z).mpr hz
      rcases Finset.mem_image.mp hzmem with ⟨i, _, rfl⟩
      exact ⟨(label i).val, (label i).isLt, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩⟩
    have hBsub : ∀ j z, z ∈ B j → -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
      intro j z hz
      simp only [B, Finset.mem_image, Finset.mem_filter] at hz
      rcases hz with ⟨i, _, rfl⟩
      exact (mem_letters_iff n _).mp (Finset.mem_image_of_mem signedLetter (Finset.mem_univ i))
    let P0 := ((B 0).image Int.natAbs).erase 0
    let P : List (Finset ℕ) := (List.range k).map fun r => (B (2 * r + 2)).image Int.natAbs
    let MX : Finset ℕ := (P.map fun b => b.sup id).toFinset
    let E : Finset ℕ := (U \ P0).filter fun x => ∃ r ∈ Finset.range k, (x : ℤ) ∈ B (2 * r + 1)
    have h0inB0 : (0 : ℤ) ∈ B 0 := by rwa [hblock 0 (by omega)] at h0in
    have hneg0B : negate (B 0) = B 0 := by rwa [hblock 0 (by omega)] at hneg0
    have hP0sub : P0 ⊆ U := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxim⟩
      rcases Finset.mem_image.mp hxim with ⟨z, hz, rfl⟩
      have := hBsub 0 z hz
      rw [Finset.mem_Icc]; omega
    have hB0eq : B 0 = mkBlock0 P0 := by
      ext z
      rw [mem_mkBlock0]
      constructor
      · intro hz
        by_cases hz0 : z = 0
        · left; exact hz0
        · right
          exact Finset.mem_erase.mpr ⟨Int.natAbs_ne_zero.mpr hz0, Finset.mem_image_of_mem _ hz⟩
      · rintro (rfl | hz)
        · exact h0inB0
        · rcases Finset.mem_erase.mp hz with ⟨_, hxim⟩
          rcases Finset.mem_image.mp hxim with ⟨w, hw, hweq⟩
          have : z = w ∨ z = -w := Int.natAbs_eq_natAbs_iff.mp hweq.symm
          rcases this with rfl | rfl
          · exact hw
          · rw [← hneg0B]; exact Finset.mem_image_of_mem _ hw
    have hnegpairB : ∀ r < k, B (2 * r + 2) = negate (B (2 * r + 1)) := by
      intro r hr
      have := hnegpair r (Finset.mem_range.mpr hr)
      rwa [hblock (2 * r + 2) (by omega), hblock (2 * r + 1) (by omega)] at this
    have hBnot0 : ∀ j, 0 < j → (0 : ℤ) ∉ B j := fun j hj h0 =>
      Finset.disjoint_left.mp (hBdisj 0 j (by omega)) h0inB0 h0
    have hPtype : IsTypeAPart k (U \ P0) MX P := by
      refine ⟨by simp [P], ?_, ?_, ?_, ?_, rfl⟩
      · intro b hb
        simp only [P, List.mem_map, List.mem_range] at hb
        rcases hb with ⟨r, hr, rfl⟩
        have hbne : (B (2 * r + 2)).Nonempty := by
          have := hne (2 * r + 2) (Finset.mem_range.mpr (by omega))
          rwa [hblock (2 * r + 2) (by omega)] at this
        exact hbne.image Int.natAbs
      · rw [List.pairwise_iff_getElem]
        intro r1 r2 h1 h2 hlt
        simp only [P, List.length_map, List.length_range] at h1 h2
        simp only [P, List.getElem_map, List.getElem_range]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨z1, hz1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨z2, hz2, hEq⟩
        rcases Int.natAbs_eq_natAbs_iff.mp hEq with h1eq | h1neg
        · exact Finset.disjoint_left.mp (hBdisj (2 * r1 + 2) (2 * r2 + 2) (by omega)) (h1eq ▸ hz1) hz2
        · have hz1' : z1 ∈ B (2 * r2 + 1) := by
            rw [hnegpairB r2 h2] at hz2
            rcases Finset.mem_image.mp hz2 with ⟨w, hw, hweq⟩
            have : z1 = w := by omega
            rwa [this]
          exact Finset.disjoint_left.mp (hBdisj (2 * r1 + 2) (2 * r2 + 1) (by omega)) hz1 hz1'
      · ext x
        rw [mem_foldr_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨b, hb, hxb⟩
          simp only [P, List.mem_map, List.mem_range] at hb
          rcases hb with ⟨r, hr, rfl⟩
          rcases Finset.mem_image.mp hxb with ⟨z, hz, rfl⟩
          have hzb := hBsub (2 * r + 2) z hz
          have hz0 : z ≠ 0 := fun h => hBnot0 (2 * r + 2) (by omega) (h ▸ hz)
          refine ⟨by rw [Finset.mem_Icc]; omega, ?_⟩
          intro hzP0
          have hzB0 : z ∈ B 0 := by rw [hB0eq, mem_mkBlock0]; exact Or.inr hzP0
          exact Finset.disjoint_left.mp (hBdisj 0 (2 * r + 2) (by omega)) hzB0 hz
        · rintro ⟨hxU, hxnotP0⟩
          have hxIcc := Finset.mem_Icc.mp hxU
          rcases hBcover (x : ℤ) ⟨by omega, by omega⟩ with ⟨j, hj, hxj⟩
          have hj0 : j ≠ 0 := by
            intro h; subst h
            rw [hB0eq, mem_mkBlock0] at hxj
            rcases hxj with h | h
            · omega
            · exact hxnotP0 (by simpa using h)
          rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hjeq : j = 2 * r + 1 := by omega
            subst hjeq
            have hrk : r < k := by omega
            refine ⟨(B (2 * r + 2)).image Int.natAbs, ?_, ?_⟩
            · simp only [P, List.mem_map, List.mem_range]; exact ⟨r, hrk, rfl⟩
            · refine Finset.mem_image.mpr ⟨-(x : ℤ), ?_, by simp⟩
              rw [hnegpairB r hrk]; exact Finset.mem_image_of_mem _ hxj
          · have hjeq : j = 2 * r + 2 := by omega
            subst hjeq
            have hrk : r < k := by omega
            refine ⟨(B (2 * r + 2)).image Int.natAbs, ?_, ?_⟩
            · simp only [P, List.mem_map, List.mem_range]; exact ⟨r, hrk, rfl⟩
            · exact Finset.mem_image.mpr ⟨(x : ℤ), hxj, by simp⟩
      · rw [List.pairwise_iff_getElem]
        intro r1 r2 h1 h2 hlt
        simp only [P, List.length_map, List.length_range] at h1 h2
        simp only [P, List.getElem_map, List.getElem_range]
        have := hminlt (r1 + 1) (Finset.mem_range.mpr (by omega))
          (r2 + 1) (Finset.mem_range.mpr (by omega)) (by omega)
        have h21 : 2 * (r1 + 1) = 2 * r1 + 2 := by omega
        have h22 : 2 * (r2 + 1) = 2 * r2 + 2 := by omega
        rw [h21, h22, hblock (2 * r1 + 2) (by omega), hblock (2 * r2 + 2) (by omega)] at this
        exact this
    have hPmem : P ∈ typeAParts k (U \ P0) MX := typeAParts_complete k (U \ P0) MX P hPtype
    have hMXsub : MX ⊆ U \ P0 := by
      intro M hM
      simp only [MX, List.mem_toFinset, List.mem_map] at hM
      rcases hM with ⟨b, hb, rfl⟩
      have hbne : b.Nonempty := hPtype.2.1 b hb
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup b hbne id
      have hmS : m ∈ P.foldr (· ∪ ·) ∅ := mem_foldr_union.mpr ⟨b, hb, hm⟩
      rw [hPtype.2.2.2.1] at hmS
      rw [hmax]; exact hmS
    have hMXcard : MX.card = k := by
      have hnodup := (typeAParts_maxes k (U \ P0) MX hMXsub P hPmem).1
      rw [← (typeAParts_maxes k (U \ P0) MX hMXsub P hPmem).2, List.toFinset_card_of_nodup hnodup,
        List.length_map, hPtype.1]
    have hMXpow : MX ∈ U.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hMXsub.trans Finset.sdiff_subset, hMXcard⟩
    have hP0pow : P0 ∈ (U \ MX).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hP0sub hx, fun h => (Finset.mem_sdiff.mp (hMXsub h)).2 hx⟩
    have hEpow : E ∈ ((U \ P0) \ (P.map minNat).toFinset).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, r, hr, hxr⟩
      rw [Finset.mem_sdiff]
      refine ⟨hxS, ?_⟩
      intro hxmin
      simp only [List.mem_toFinset, List.mem_map, P, List.mem_range] at hxmin
      rcases hxmin with ⟨b, ⟨s, hs, rfl⟩, rfl⟩
      have hmin_in : (minAbs (B (2 * s + 2)) : ℤ) ∈ B (2 * s + 2) := by
        have := hminpos s (Finset.mem_range.mpr hs)
        rwa [hblock (2 * s + 2) (by omega)] at this
      exact Finset.disjoint_left.mp (hBdisj (2 * r + 1) (2 * s + 2) (by omega)) hxr hmin_in
    have hodd : ∀ r < k, mkBlockOdd E ((B (2 * r + 2)).image Int.natAbs) = B (2 * r + 1) := by
      intro r hrk
      ext z
      by_cases hz0 : z = 0
      · subst hz0
        simp only [hBnot0 (2 * r + 1) (by omega), iff_false]
        intro hmem
        have : (0 : ℕ) ∈ (mkBlockOdd E ((B (2 * r + 2)).image Int.natAbs)).image Int.natAbs :=
          Finset.mem_image.mpr ⟨0, hmem, rfl⟩
        rw [natAbs_mkBlockOdd] at this
        rcases Finset.mem_image.mp this with ⟨w, hw, hweq⟩
        exact hBnot0 (2 * r + 2) (by omega) (Int.natAbs_eq_zero.mp hweq ▸ hw)
      · have hxpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
        have hmemS : z.natAbs ∈ (B (2 * r + 2)).image Int.natAbs → z.natAbs ∈ U \ P0 := by
          intro hm
          have : z.natAbs ∈ P.foldr (· ∪ ·) ∅ :=
            mem_foldr_union.mpr ⟨(B (2 * r + 2)).image Int.natAbs,
              by simp only [P, List.mem_map, List.mem_range]; exact ⟨r, hrk, rfl⟩, hm⟩
          rwa [hPtype.2.2.2.1] at this
        rcases Int.natAbs_eq z with hzeq | hzeq
        · rw [hzeq, pos_mem_mkBlockOdd hxpos]
          constructor
          · rintro ⟨hm, hE'⟩
            rcases Finset.mem_filter.mp hE' with ⟨_, s, hs, hxs⟩
            have hs' : s < k := Finset.mem_range.mp hs
            by_cases hrs : s = r
            · subst hrs; exact hxs
            · rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
              have hxs2 : -(z.natAbs : ℤ) ∈ B (2 * s + 2) := by
                rw [hnegpairB s hs']; exact Finset.mem_image_of_mem _ hxs
              rcases Int.natAbs_eq w with hw1 | hw1
              · rw [hweq] at hw1
                exact absurd (hw1 ▸ hw) (Finset.disjoint_left.mp (hBdisj (2 * s + 1) (2 * r + 2) (by omega)) hxs)
              · rw [hweq] at hw1
                exact absurd (hw1 ▸ hw) (Finset.disjoint_left.mp (hBdisj (2 * s + 2) (2 * r + 2) (by omega)) hxs2)
          · intro hzB
            have hm : z.natAbs ∈ (B (2 * r + 2)).image Int.natAbs := by
              refine Finset.mem_image.mpr ⟨-(z.natAbs : ℤ), ?_, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
              rw [hnegpairB r hrk]; exact Finset.mem_image_of_mem _ hzB
            exact ⟨hm, Finset.mem_filter.mpr ⟨hmemS hm, r, Finset.mem_range.mpr hrk, hzB⟩⟩
        · rw [hzeq, neg_mem_mkBlockOdd hxpos]
          constructor
          · rintro ⟨hm, hnotE⟩
            have hmS := hmemS hm
            rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
            rcases Int.natAbs_eq w with hw1 | hw1
            · rw [hweq] at hw1
              rw [hnegpairB r hrk] at hw
              rcases Finset.mem_image.mp hw with ⟨v, hv, hveq⟩
              have : -(z.natAbs : ℤ) = v := by omega
              rwa [this]
            · rw [hweq] at hw1
              exfalso
              apply hnotE
              refine Finset.mem_filter.mpr ⟨hmS, r, Finset.mem_range.mpr hrk, ?_⟩
              rw [hnegpairB r hrk] at hw
              rcases Finset.mem_image.mp hw with ⟨v, hv, hveq⟩
              have : (z.natAbs : ℤ) = v := by omega
              rwa [this]
          · intro hzB
            have hm : z.natAbs ∈ (B (2 * r + 2)).image Int.natAbs := by
              refine Finset.mem_image.mpr ⟨(z.natAbs : ℤ), ?_, Int.natAbs_natCast z.natAbs⟩
              rw [hnegpairB r hrk]
              exact Finset.mem_image.mpr ⟨-(z.natAbs : ℤ), hzB, by simp⟩
            refine ⟨hm, ?_⟩
            intro hE'
            rcases Finset.mem_filter.mp hE' with ⟨_, s, hs, hxs⟩
            have hpos : (z.natAbs : ℤ) ∈ B (2 * r + 2) := by
              rw [hnegpairB r hrk]
              exact Finset.mem_image.mpr ⟨-(z.natAbs : ℤ), hzB, by simp⟩
            exact Finset.disjoint_left.mp (hBdisj (2 * s + 1) (2 * r + 2) (by omega)) hxs hpos
    have hmkEq : mkPart P0 P E = (List.range (2 * k + 1)).map B := by
      apply List.ext_getElem (by simp [mkPart_length, P])
      intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj2
      have hget1 : (mkPart P0 P E)[j] = (mkPart P0 P E)[j]?.getD ∅ := by
        rw [List.getElem?_eq_getElem hj1]; rfl
      have hget2 : ((List.range (2 * k + 1)).map B)[j] = B j := by simp
      rw [hget1, hget2]
      by_cases hj0 : j = 0
      · subst hj0; rw [mkPart_get_zero, hB0eq]
      · rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hjeq : j = 2 * r + 1 := by omega
          subst hjeq
          have hrk : r < k := by omega
          have hrP : r < P.length := by simp [P, hrk]
          rw [mkPart_get_odd, List.getElem?_eq_getElem hrP]
          simp only [Option.map_some, Option.getD_some, P, List.getElem_map, List.getElem_range]
          exact hodd r hrk
        · have hjeq : j = 2 * r + 2 := by omega
          subst hjeq
          have hrk : r < k := by omega
          have hrP : r < P.length := by simp [P, hrk]
          rw [mkPart_get_even, List.getElem?_eq_getElem hrP]
          simp only [Option.map_some, Option.getD_some, P, List.getElem_map, List.getElem_range]
          rw [← negate_mkBlockOdd, hodd r hrk, hnegpairB r hrk]
    simp only [allParts, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨MX, hMXpow, P0, hP0pow, P, hPmem, E, hEpow, hmkEq⟩
  · -- part ∈ allParts n k → part ∈ partitions
    intro hpart
    simp only [allParts, Finset.mem_biUnion, Finset.mem_image] at hpart
    rcases hpart with ⟨MX, hMXpow, P0, hP0pow, P, hPmem, E, hEpow, rfl⟩
    rcases Finset.mem_powersetCard.mp hMXpow with ⟨hMXU, hMXcard⟩
    have hP0sub : P0 ⊆ U \ MX := Finset.mem_powerset.mp hP0pow
    have hP0U : P0 ⊆ U := hP0sub.trans Finset.sdiff_subset
    have hMXS : MX ⊆ U \ P0 := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hMXU hx, fun h => (Finset.mem_sdiff.mp (hP0sub h)).2 hx⟩
    have hPtype : IsTypeAPart k (U \ P0) MX P := typeAParts_sound k (U \ P0) MX hMXS hMXcard P hPmem
    have hPlen : P.length = k := hPtype.1
    have hEsub : E ⊆ (U \ P0) \ (P.map minNat).toFinset := Finset.mem_powerset.mp hEpow
    simp only [partitions, Finset.mem_filter, Finset.mem_image, labelings, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · -- construct labeling
      have hex : ∀ i : Fin (2 * n + 1), ∃ j : Fin (2 * k + 1),
          signedLetter i ∈ block (mkPart P0 P E) j.val := by
        intro i
        have hi := (mem_letters_iff n (signedLetter i)).mp
          (Finset.mem_image_of_mem signedLetter (Finset.mem_univ i))
        rcases (mkPart_mem_unique (E := E) hP0U hPtype hi).exists with ⟨j, hj, hmem⟩
        exact ⟨⟨j, hj⟩, hmem⟩
      let label : Fin (2 * n + 1) → Fin (2 * k + 1) := fun i => Classical.choose (hex i)
      refine ⟨label, ?_⟩
      apply List.ext_getElem (by simp [mkPart_length, hPtype.1])
      intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      have hget1 : ((List.range (2 * k + 1)).map fun j =>
          (signedIndices.filter fun i => (label i).val = j).image signedLetter)[j] =
          (signedIndices.filter fun i => (label i).val = j).image signedLetter := by simp
      have hget2 : (mkPart P0 P E)[j] = block (mkPart P0 P E) j := by
        simp only [block, List.getElem?_eq_getElem hj2, Option.getD_some]
      rw [hget1, hget2]
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, signedIndices, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hli, rfl⟩
        rw [← hli]
        exact Classical.choose_spec (hex i)
      · intro hz
        have hzin : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [block, mkPart_get_zero, mem_mkBlock0] at hz
            rcases hz with rfl | hz
            · omega
            · have := Finset.mem_Icc.mp (hP0U hz); omega
          · rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
            · have hjeq : j = 2 * r + 1 := by omega
              subst hjeq
              have hrP : r < P.length := by omega
              simp only [block, mkPart_get_odd, List.getElem?_eq_getElem hrP,
                Option.map_some, Option.getD_some] at hz
              have hm : z.natAbs ∈ P[r] := by
                have := Finset.mem_image_of_mem Int.natAbs hz
                rwa [natAbs_mkBlockOdd] at this
              have hS : z.natAbs ∈ U \ P0 := by
                rw [← hPtype.2.2.2.1]; exact mem_foldr_union.mpr ⟨P[r], List.getElem_mem hrP, hm⟩
              have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hS).1; omega
            · have hjeq : j = 2 * r + 2 := by omega
              subst hjeq
              have hrP : r < P.length := by omega
              simp only [block, mkPart_get_even, List.getElem?_eq_getElem hrP,
                Option.map_some, Option.getD_some] at hz
              have hm : z.natAbs ∈ P[r] := by
                have := Finset.mem_image_of_mem Int.natAbs hz
                rwa [natAbs_mkBlockEven] at this
              have hS : z.natAbs ∈ U \ P0 := by
                rw [← hPtype.2.2.2.1]; exact mem_foldr_union.mpr ⟨P[r], List.getElem_mem hrP, hm⟩
              have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hS).1; omega
        rcases Finset.mem_image.mp ((mem_letters_iff n z).mpr hzin) with ⟨i, _, rfl⟩
        refine ⟨i, ?_, rfl⟩
        have huniq := mkPart_mem_unique (E := E) hP0U hPtype hzin
        exact huniq.unique ⟨(label i).isLt, Classical.choose_spec (hex i)⟩ ⟨hj1, hz⟩
    · -- standard (mkPart P0 P E)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hjk : j < 2 * k + 1 := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0; exact ⟨0, by simp [block, mkPart_get_zero, mkBlock0]⟩
        · rcases Nat.even_or_odd (j - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hjeq : j = 2 * r + 1 := by omega
            subst hjeq
            have hrP : r < P.length := by omega
            simp only [block, mkPart_get_odd, List.getElem?_eq_getElem hrP,
              Option.map_some, Option.getD_some]
            exact (hPtype.2.1 P[r] (List.getElem_mem hrP)).image _
          · have hjeq : j = 2 * r + 2 := by omega
            subst hjeq
            have hrP : r < P.length := by omega
            simp only [block, mkPart_get_even, List.getElem?_eq_getElem hrP,
              Option.map_some, Option.getD_some]
            exact (hPtype.2.1 P[r] (List.getElem_mem hrP)).image _
      · simp [block, mkPart_get_zero, mkBlock0]
      · simp only [block, mkPart_get_zero, negate, negate_mkBlock0]
      · intro r hr
        have hrP : r < P.length := hPtype.1.symm ▸ Finset.mem_range.mp hr
        simp only [block, mkPart_get_even, mkPart_get_odd, List.getElem?_eq_getElem hrP,
          Option.map_some, Option.getD_some, negate, negate_mkBlockOdd]
      · intro r hr
        have hrP : r < P.length := hPtype.1.symm ▸ Finset.mem_range.mp hr
        have hbne : P[r].Nonempty := hPtype.2.1 P[r] (List.getElem_mem hrP)
        simp only [block, mkPart_get_even, List.getElem?_eq_getElem hrP,
          Option.map_some, Option.getD_some, minAbs, natAbs_mkBlockEven]
        have hmin_mem : minNat P[r] ∈ P[r] := by
          rw [minNat_eq_min' hbne]; exact Finset.min'_mem P[r] hbne
        have hmin_pos : 0 < minNat P[r] := by
          have hS : minNat P[r] ∈ U \ P0 := by
            rw [← hPtype.2.2.2.1]; exact mem_foldr_union.mpr ⟨P[r], List.getElem_mem hrP, hmin_mem⟩
          exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hS).1).1
        have hmin_notE : minNat P[r] ∉ E := fun h =>
          (Finset.mem_sdiff.mp (hEsub h)).2
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨P[r], List.getElem_mem hrP, rfl⟩))
        change (minNat P[r] : ℤ) ∈ mkBlockEven E P[r]
        rw [pos_mem_mkBlockEven hmin_pos]
        exact ⟨hmin_mem, hmin_notE⟩
      · intro r hr t ht hlt
        have hrk : r < k + 1 := Finset.mem_range.mp hr
        have htk : t < k + 1 := Finset.mem_range.mp ht
        cases r with
        | zero =>
          cases t with
          | zero => omega
          | succ t' =>
            have ht'P : t' < P.length := by omega
            have hbne : P[t'].Nonempty := hPtype.2.1 P[t'] (List.getElem_mem ht'P)
            have h0min : minAbs (block (mkPart P0 P E) 0) = 0 := by
              have h0in' : 0 ∈ (mkBlock0 P0).image Int.natAbs :=
                Finset.mem_image.mpr ⟨0, by simp [mkBlock0], rfl⟩
              change minNat ((mkBlock0 P0).image Int.natAbs) = 0
              rw [minNat_eq_min' ⟨0, h0in'⟩]
              exact Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 h0in')
            have h2t : 2 * (t' + 1) = 2 * t' + 2 := by omega
            rw [h0min, h2t]
            simp only [block, mkPart_get_even, List.getElem?_eq_getElem ht'P,
              Option.map_some, Option.getD_some, minAbs, natAbs_mkBlockEven]
            change 0 < minNat P[t']
            rw [minNat_eq_min' hbne]
            have hS : P[t'].min' hbne ∈ U \ P0 := by
              rw [← hPtype.2.2.2.1]
              exact mem_foldr_union.mpr ⟨P[t'], List.getElem_mem ht'P, Finset.min'_mem P[t'] hbne⟩
            exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hS).1).1
        | succ r' =>
          cases t with
          | zero => omega
          | succ t' =>
            have hr'P : r' < P.length := by omega
            have ht'P : t' < P.length := by omega
            have h2r : 2 * (r' + 1) = 2 * r' + 2 := by omega
            have h2t : 2 * (t' + 1) = 2 * t' + 2 := by omega
            rw [h2r, h2t]
            simp only [block, mkPart_get_even, List.getElem?_eq_getElem hr'P,
              List.getElem?_eq_getElem ht'P, Option.map_some, Option.getD_some, minAbs,
              natAbs_mkBlockEven]
            exact List.pairwise_iff_getElem.mp hPtype.2.2.2.2.1 r' t' hr'P ht'P (by omega)

private lemma sum_pow_card_powerset (q : Polynomial ℕ) (S : Finset ℕ) :
    S.powerset.sum (fun E => q ^ E.card) = (1 + q) ^ S.card := by
  have h1 : S.powerset.sum (fun E => q ^ E.card) =
      S.powerset.sum (fun E => (E.prod fun _ => q) * ((S \ E).prod fun _ => (1 : Polynomial ℕ))) := by
    apply Finset.sum_congr rfl
    intro E _
    simp [Finset.prod_const]
  rw [h1, ← Finset.prod_add (s := S) (f := fun _ => q) (g := fun _ => (1 : Polynomial ℕ))]
  simp [Finset.prod_const, add_comm]

private lemma two_mul_triangle (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have heven : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      rw [this]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n k
  dsimp only
  rw [partitions_eq_allParts n k]
  let q := (Polynomial.X : Polynomial ℕ)
  let U := Finset.Icc 1 n
  let rcbFn : List (Finset ℤ) → ℕ := fun partition =>
    ((((Finset.univ : Finset (Fin (2 * n + 1))).image fun i => (i.val : ℤ) - (n : ℤ)).product
        (Finset.range (2 * k + 1))).filter fun p =>
      (∃ i ∈ Finset.range p.2, p.1 ∈ partition[i]?.getD ∅) ∧
      0 < p.1 ∧ p.1 ≤ (((partition[p.2]?.getD ∅).sup Int.natAbs : ℕ) : ℤ)).card
  change (allParts n k).sum (fun partition => q ^ rcbFn partition) =
      q ^ (k * (k - 1)) * qStirlingAux q n k
  -- Unfold allParts using mkPart_inj for pairwise disjointness at all 4 levels
  have hsum_all : (allParts n k).sum (fun partition => q ^ rcbFn partition) =
      (U.powersetCard k).sum fun MX =>
        (U \ MX).powerset.sum fun P0 =>
          (typeAParts k (U \ P0) MX).sum fun P =>
            ((U \ P0) \ (P.map minNat).toFinset).powerset.sum fun E =>
              q ^ rcbFn (mkPart P0 P E) := by
    unfold allParts
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro MX hMXpow
      rcases Finset.mem_powersetCard.mp hMXpow with ⟨hMXU, hMXcard⟩
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro P0 hP0pow
        have hP0sub : P0 ⊆ U \ MX := Finset.mem_powerset.mp hP0pow
        have hP0U : P0 ⊆ U := hP0sub.trans Finset.sdiff_subset
        have hMXS : MX ⊆ U \ P0 := fun x hx =>
          Finset.mem_sdiff.mpr ⟨hMXU hx, fun h => (Finset.mem_sdiff.mp (hP0sub h)).2 hx⟩
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro P hPmem
          have hPtype := typeAParts_sound k (U \ P0) MX hMXS hMXcard P hPmem
          rw [Finset.sum_image]
          intro E1 hE1 E2 hE2 heq
          exact (mkPart_inj hP0U hP0U hPtype hPtype
            ((Finset.mem_powerset.mp hE1).trans Finset.sdiff_subset)
            ((Finset.mem_powerset.mp hE2).trans Finset.sdiff_subset) heq).2.2.2
        · intro P1 hP1 P2 hP2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro part hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨E1, hE1, rfl⟩
          rcases hp2 with ⟨E2, hE2, heq⟩
          have hT1 := typeAParts_sound k (U \ P0) MX hMXS hMXcard P1 hP1
          have hT2 := typeAParts_sound k (U \ P0) MX hMXS hMXcard P2 hP2
          exact hne (mkPart_inj hP0U hP0U hT1 hT2
            ((Finset.mem_powerset.mp hE1).trans Finset.sdiff_subset)
            ((Finset.mem_powerset.mp hE2).trans Finset.sdiff_subset) heq.symm).2.2.1
      · intro P01 hP01 P02 hP02 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro part hp1 hp2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨P1, hP1, E1, hE1, rfl⟩
        rcases hp2 with ⟨P2, hP2, E2, hE2, heq⟩
        have hP01U : P01 ⊆ U := (Finset.mem_powerset.mp hP01).trans Finset.sdiff_subset
        have hP02U : P02 ⊆ U := (Finset.mem_powerset.mp hP02).trans Finset.sdiff_subset
        have hMXS1 : MX ⊆ U \ P01 := fun x hx =>
          Finset.mem_sdiff.mpr ⟨hMXU hx, fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP01 h)).2 hx⟩
        have hMXS2 : MX ⊆ U \ P02 := fun x hx =>
          Finset.mem_sdiff.mpr ⟨hMXU hx, fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP02 h)).2 hx⟩
        have hT1 := typeAParts_sound k (U \ P01) MX hMXS1 hMXcard P1 hP1
        have hT2 := typeAParts_sound k (U \ P02) MX hMXS2 hMXcard P2 hP2
        exact hne (mkPart_inj hP01U hP02U hT1 hT2
          ((Finset.mem_powerset.mp hE1).trans Finset.sdiff_subset)
          ((Finset.mem_powerset.mp hE2).trans Finset.sdiff_subset) heq.symm).2.1
    · intro MX1 hMX1 MX2 hMX2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro part hp1 hp2
      simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨P01, hP01, P1, hP1, E1, hE1, rfl⟩
      rcases hp2 with ⟨P02, hP02, P2, hP2, E2, hE2, heq⟩
      rcases Finset.mem_powersetCard.mp hMX1 with ⟨hMX1U, hMX1c⟩
      rcases Finset.mem_powersetCard.mp hMX2 with ⟨hMX2U, hMX2c⟩
      have hP01U : P01 ⊆ U := (Finset.mem_powerset.mp hP01).trans Finset.sdiff_subset
      have hP02U : P02 ⊆ U := (Finset.mem_powerset.mp hP02).trans Finset.sdiff_subset
      have hMXS1 : MX1 ⊆ U \ P01 := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hMX1U hx, fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP01 h)).2 hx⟩
      have hMXS2 : MX2 ⊆ U \ P02 := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hMX2U hx, fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP02 h)).2 hx⟩
      have hT1 := typeAParts_sound k (U \ P01) MX1 hMXS1 hMX1c P1 hP1
      have hT2 := typeAParts_sound k (U \ P02) MX2 hMXS2 hMX2c P2 hP2
      exact hne (mkPart_inj hP01U hP02U hT1 hT2
        ((Finset.mem_powerset.mp hE1).trans Finset.sdiff_subset)
        ((Finset.mem_powerset.mp hE2).trans Finset.sdiff_subset) heq.symm).1
  rw [hsum_all]
  have hstep123 : ∀ MX ∈ U.powersetCard k,
      ((U \ MX).powerset.sum fun P0 =>
        (typeAParts k (U \ P0) MX).sum fun P =>
          ((U \ P0) \ (P.map minNat).toFinset).powerset.sum fun E =>
            q ^ rcbFn (mkPart P0 P E)) =
      q ^ (k * (k - 1)) * prodMX_B q U MX := by
    intro MX hMXpow
    rcases Finset.mem_powersetCard.mp hMXpow with ⟨hMXU, hMXcard⟩
    have hP0_eval : ∀ P0 ∈ (U \ MX).powerset,
        ((typeAParts k (U \ P0) MX).sum fun P =>
          ((U \ P0) \ (P.map minNat).toFinset).powerset.sum fun E =>
            q ^ rcbFn (mkPart P0 P E)) =
        q ^ (k * (k - 1)) *
          (q ^ (2 * P0.sum (cntAbove MX)) * (1 + q) ^ ((U \ MX) \ P0).card *
            prodMX (q ^ 2) (U \ P0) MX) := by
      intro P0 hP0pow
      have hP0sub : P0 ⊆ U \ MX := Finset.mem_powerset.mp hP0pow
      have hP0U : P0 ⊆ U := hP0sub.trans Finset.sdiff_subset
      have hMXS : MX ⊆ U \ P0 := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hMXU hx, fun h => (Finset.mem_sdiff.mp (hP0sub h)).2 hx⟩
      have hP_eval : ∀ P ∈ typeAParts k (U \ P0) MX,
          (((U \ P0) \ (P.map minNat).toFinset).powerset.sum fun E =>
            q ^ rcbFn (mkPart P0 P E)) =
          q ^ (2 * P0.sum (cntAbove MX)) * (1 + q) ^ ((U \ MX) \ P0).card *
            (q ^ 2) ^ rcbPos P := by
        intro P hPmem
        have hPtype := typeAParts_sound k (U \ P0) MX hMXS hMXcard P hPmem
        have hE_eval : ∀ E ∈ ((U \ P0) \ (P.map minNat).toFinset).powerset,
            q ^ rcbFn (mkPart P0 P E) =
            q ^ (2 * P0.sum (cntAbove MX)) * (q ^ 2) ^ rcbPos P * q ^ E.card := by
          intro E hEpow
          have hEsub : E ⊆ U \ P0 := (Finset.mem_powerset.mp hEpow).trans Finset.sdiff_subset
          have hrcb : rcbFn (mkPart P0 P E) = E.card + 2 * P0.sum (cntAbove MX) + 2 * rcbPos P := rcb_mkPart hP0U hPtype hEsub
          rw [hrcb, pow_add, pow_add, pow_mul]
          ring
        rw [Finset.sum_congr rfl hE_eval, ← Finset.mul_sum, sum_pow_card_powerset]
        have hmins_sub : (P.map minNat).toFinset ⊆ U \ P0 := by
          intro x hx
          simp only [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨b, hb, rfl⟩
          have hbne := hPtype.2.1 b hb
          rw [minNat_eq_min' hbne, ← hPtype.2.2.2.1]
          exact mem_foldr_union.mpr ⟨b, hb, Finset.min'_mem b hbne⟩
        have hmins_nodup : (P.map minNat).Nodup := by
          have hpw : (P.map minNat).Pairwise (· < ·) :=
            List.pairwise_map.mpr hPtype.2.2.2.2.1
          exact hpw.imp (fun h => ne_of_lt h)
        have hmins_card : (P.map minNat).toFinset.card = k := by
          rw [List.toFinset_card_of_nodup hmins_nodup, List.length_map, hPtype.1]
        have hcard_eq : ((U \ P0) \ (P.map minNat).toFinset).card = ((U \ MX) \ P0).card := by
          have hsdiff_comm : (U \ MX) \ P0 = (U \ P0) \ MX := by
            ext x; simp only [Finset.mem_sdiff]; tauto
          rw [hsdiff_comm, Finset.card_sdiff_of_subset hmins_sub, Finset.card_sdiff_of_subset hMXS, hmins_card, hMXcard]
        rw [hcard_eq]
        ring
      rw [Finset.sum_congr rfl hP_eval, ← Finset.mul_sum,
        step2_typeA (q ^ 2) k (U \ P0) MX hMXS hMXcard, ← pow_mul, two_mul_triangle]
      ring
    rw [Finset.sum_congr rfl hP0_eval, ← Finset.mul_sum, step3_recombine q U MX]
  rw [Finset.sum_congr rfl hstep123, ← Finset.mul_sum]
  congr 1
  exact F_B_eq_qStirling q n U (by simp [U]) k
