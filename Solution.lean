import Defs

namespace WrittenOnTheWallII.GraphConjecture255

open SimpleGraph

section SharpConstruction

private inductive Vert (k m : ℕ) : Type
  | root
  | hub (i : Fin k)
  | grid (i : Fin k) (p q : Fin m)
  deriving DecidableEq

private instance (k m : ℕ) : Nonempty (Vert k m) := ⟨.root⟩

private def vertEquiv (k m : ℕ) :
    Vert k m ≃ Unit ⊕ Fin k ⊕ (Fin k × Fin m × Fin m) where
  toFun
    | .root => Sum.inl ()
    | .hub i => Sum.inr (Sum.inl i)
    | .grid i p q => Sum.inr (Sum.inr (i, p, q))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .hub i
    | Sum.inr (Sum.inr (i, p, q)) => .grid i p q
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | ⟨i, p, q⟩ <;> rfl

private instance (k m : ℕ) : Fintype (Vert k m) :=
  Fintype.ofEquiv _ (vertEquiv k m).symm

private lemma card_vert (k m : ℕ) : Fintype.card (Vert k m) = 1 + k + k * m * m := by
  rw [Fintype.card_congr (vertEquiv k m)]
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_assoc, Nat.add_assoc]

private def sharpAdj (k m : ℕ) : Vert k m → Vert k m → Prop
  | .root, .hub _ => True
  | .hub _, .root => True
  | .hub i, .grid j _ _ => i = j
  | .grid j _ _, .hub i => j = i
  | .grid i p q, .grid i' p' q' => (i ≠ i' ∨ p ≠ p' ∨ q ≠ q') ∧ (p = p' ∨ q = q')
  | _, _ => False

private instance (k m : ℕ) : DecidableRel (sharpAdj k m) := fun u v => by
  cases u <;> cases v <;> unfold sharpAdj <;> infer_instance

private def sharpGraph (k m : ℕ) : SimpleGraph (Vert k m) where
  Adj := sharpAdj k m
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [sharpAdj] at h ⊢
    · exact h.symm
    · exact h.symm
    · rcases h with ⟨hne, hpq⟩
      refine ⟨?_, ?_⟩
      · rcases hne with h1 | h2 | h3
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h2.symm)
        · exact Or.inr (Or.inr h3.symm)
      · rcases hpq with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm⟩
  loopless := ⟨fun u h => by
    cases u <;> simp [sharpAdj] at h⟩

private instance (k m : ℕ) : DecidableRel (sharpGraph k m).Adj :=
  inferInstanceAs (DecidableRel (sharpAdj k m))

private lemma sharpGraph_edist_le_two {k m : ℕ} (u v : Vert k m) :
    (sharpGraph k m).edist u v ≤ 2 := by
  have step1 {a b : Vert k m} (h : (sharpGraph k m).Adj a b) : (sharpGraph k m).edist a b ≤ 2 := by
    calc (sharpGraph k m).edist a b ≤ (Walk.cons h Walk.nil).length := edist_le _
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  have step2 {a b c : Vert k m} (h1 : (sharpGraph k m).Adj a b) (h2 : (sharpGraph k m).Adj b c) :
      (sharpGraph k m).edist a c ≤ 2 := by
    calc (sharpGraph k m).edist a c ≤ (Walk.cons h1 (Walk.cons h2 Walk.nil)).length := edist_le _
      _ = 2 := by simp
  cases u with
  | root =>
    cases v with
    | root => simp
    | hub i => exact step1 trivial
    | grid i p q => exact step2 (b := .hub i) trivial rfl
  | hub i =>
    cases v with
    | root => exact step1 trivial
    | hub j => exact step2 (b := .root) trivial trivial
    | grid j p q =>
      by_cases hij : i = j
      · exact step1 (by simp [sharpGraph, sharpAdj, hij])
      · exact step2 (b := .grid i p q) rfl ⟨Or.inl hij, Or.inl rfl⟩
  | grid i p q =>
    cases v with
    | root => exact step2 (b := .hub i) rfl trivial
    | hub j =>
      by_cases hij : i = j
      · exact step1 (by simp [sharpGraph, sharpAdj, hij])
      · exact step2 (b := .grid j p q) ⟨Or.inl hij, Or.inl rfl⟩ rfl
    | grid j p' q' =>
      by_cases hp : p = p'
      · by_cases hq : q = q'
        · by_cases hij : i = j
          · subst hp; subst hq; subst hij; simp
          · exact step1 ⟨Or.inl hij, Or.inl hp⟩
        · exact step1 ⟨Or.inr (Or.inr hq), Or.inl hp⟩
      · by_cases hq : q = q'
        · exact step1 ⟨Or.inr (Or.inl hp), Or.inr hq⟩
        · exact step2 (b := .grid i p q') ⟨Or.inr (Or.inr hq), Or.inl rfl⟩
            ⟨Or.inr (Or.inl hp), Or.inr rfl⟩

private lemma sharpGraph_connected {k m : ℕ} : (sharpGraph k m).Connected := by
  refine ⟨fun u v => ?_⟩
  have hlt : (sharpGraph k m).edist u v < ⊤ :=
    lt_of_le_of_lt (sharpGraph_edist_le_two u v) (by decide)
  exact reachable_of_edist_ne_top hlt.ne

private lemma edist_ge_two_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.edist u v := by
  by_contra hlt
  push Not at hlt
  have hne_top : G.edist u v ≠ ⊤ := (lt_trans hlt (by decide : (2 : ℕ∞) < ⊤)).ne
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
  have hlen : p.length < 2 := by
    rw [← hp] at hlt
    exact_mod_cast hlt
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact hnadj hadj
    | cons _ _ => simp at hlen

private lemma sharpGraph_eccent_eq_two {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (u : Vert k m) :
    (sharpGraph k m).eccent u = 2 := by
  apply le_antisymm
  · exact iSup_le fun v => sharpGraph_edist_le_two u v
  · cases u with
    | root =>
      let v : Vert k m := .grid ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      exact le_trans (edist_ge_two_of_ne_of_not_adj (by simp [v]) (by simp [v, sharpGraph, sharpAdj]))
        (edist_le_eccent (v := v))
    | hub i =>
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hij : i ≠ j := by
        intro h
        have hv : i.val = (i.val + 1) % k := congrArg Fin.val h
        have hi := i.isLt
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have : i.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hv; omega
      exact le_trans (edist_ge_two_of_ne_of_not_adj (by simp [hij]) (by simp [sharpGraph, sharpAdj]))
        (edist_le_eccent (v := .hub j))
    | grid i p q =>
      exact le_trans (edist_ge_two_of_ne_of_not_adj (by simp) (by simp [sharpGraph, sharpAdj]))
        (edist_le_eccent (v := .root))

private lemma sharpGraph_center_ncard {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (sharpGraph k m).center.ncard = 1 + k + k * m * m := by
  have hrad : (sharpGraph k m).radius = 2 := by
    rw [SimpleGraph.radius]
    simp [sharpGraph_eccent_eq_two hk hm]
  have hcent : (sharpGraph k m).center = Set.univ := by
    ext u
    simp [SimpleGraph.mem_center_iff, sharpGraph_eccent_eq_two hk hm, hrad]
  rw [hcent, Set.ncard_univ, Nat.card_eq_fintype_card, card_vert]

private lemma sharpGraph_totalDom_le {k m : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k m).totalDominationNumber ≤ k + 1 := by
  let D : Finset (Vert k m) := insert .root (Finset.univ.image Vert.hub)
  have hD_dom : (sharpGraph k m).IsTotalDominating D := by
    intro v
    cases v with
    | root =>
      refine ⟨.hub ⟨0, by omega⟩, ?_, trivial⟩
      simp [D]
    | hub i =>
      exact ⟨.root, by simp [D], trivial⟩
    | grid i p q =>
      refine ⟨.hub i, ?_, rfl⟩
      simp [D]
  have hD_card : D.card = k + 1 := by
    have hnot : (Vert.root : Vert k m) ∉ Finset.univ.image Vert.hub := by simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h => Vert.hub.inj h), Finset.card_univ,
      Fintype.card_fin]
  exact Nat.sInf_le ⟨D, hD_dom, hD_card⟩

private def vertSector {k m : ℕ} : Vert k m → Option (Fin k)
  | .root => none
  | .hub i => some i
  | .grid i _ _ => some i

private lemma sharpGraph_totalDom_ge {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    k + 1 ≤ (sharpGraph k m).totalDominationNumber := by
  have hne : {n | ∃ D : Finset (Vert k m), (sharpGraph k m).IsTotalNDominatingSet n D}.Nonempty := by
    let D : Finset (Vert k m) := insert .root (Finset.univ.image Vert.hub)
    refine ⟨D.card, D, ?_, rfl⟩
    intro v
    cases v with
    | root => exact ⟨.hub ⟨0, by omega⟩, by simp [D], trivial⟩
    | hub i => exact ⟨.root, by simp [D], trivial⟩
    | grid i p q => exact ⟨.hub i, by simp [D], rfl⟩
  refine le_csInf hne ?_
  rintro n ⟨D, hD_dom, rfl⟩
  by_contra hlt
  have hD_le : D.card ≤ k := by omega
  have hex_i0 : ∃ i₀ : Fin k, ∀ v ∈ D, vertSector v ≠ some i₀ := by
    by_cases hroot : (Vert.root : Vert k m) ∈ D
    · let S : Finset (Fin k) := (D.erase .root).biUnion fun v =>
        match vertSector v with
        | none => ∅
        | some i => {i}
      have hS_lt : S.card < (Finset.univ : Finset (Fin k)).card := by
        have h1 : S.card ≤ (D.erase .root).card := by
          calc S.card ≤ ∑ v ∈ D.erase .root,
                (match vertSector v with | none => (∅ : Finset (Fin k)) | some i => {i}).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ D.erase .root, 1 := by
                refine Finset.sum_le_sum fun v _ => ?_
                cases vertSector v <;> simp
            _ = (D.erase .root).card := by simp
        rw [Finset.card_erase_of_mem hroot] at h1
        have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨.root, hroot⟩
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
      refine ⟨i₀, fun v hv hsec => hi₀ ?_⟩
      have hv_ne : v ≠ .root := by intro h; subst h; simp [vertSector] at hsec
      rw [Finset.mem_biUnion]
      exact ⟨v, Finset.mem_erase.mpr ⟨hv_ne, hv⟩, by simp [hsec]⟩
    · obtain ⟨w₁, hw₁D, hw₁adj⟩ := hD_dom .root
      cases w₁ with
      | root => simp [sharpGraph] at hw₁adj
      | grid _ _ _ => simp [sharpGraph, sharpAdj] at hw₁adj
      | hub i₁ =>
        obtain ⟨w₂, hw₂D, hw₂adj⟩ := hD_dom (.hub i₁)
        cases w₂ with
        | root => exact (hroot hw₂D).elim
        | hub _ => simp [sharpGraph, sharpAdj] at hw₂adj
        | grid i₂ p₂ q₂ =>
          have hi12 : i₁ = i₂ := hw₂adj
          subst hi12
          have hne12 : (Vert.hub i₁ : Vert k m) ≠ .grid i₁ p₂ q₂ := by simp
          let S : Finset (Fin k) := (D.erase (.hub i₁)).biUnion fun v =>
            match vertSector v with
            | none => ∅
            | some i => {i}
          have hS_lt : S.card < (Finset.univ : Finset (Fin k)).card := by
            have h1 : S.card ≤ (D.erase (.hub i₁)).card := by
              calc S.card ≤ ∑ v ∈ D.erase (.hub i₁),
                    (match vertSector v with | none => (∅ : Finset (Fin k)) | some i => {i}).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _v ∈ D.erase (.hub i₁), 1 := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    cases vertSector v <;> simp
                _ = (D.erase (.hub i₁)).card := by simp
            rw [Finset.card_erase_of_mem hw₁D] at h1
            have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨.hub i₁, hw₁D⟩
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
          refine ⟨i₀, fun v hv hsec => hi₀ ?_⟩
          by_cases hvh : v = .hub i₁
          · subst hvh
            simp [vertSector] at hsec
            subst hsec
            rw [Finset.mem_biUnion]
            exact ⟨.grid i₁ p₂ q₂, Finset.mem_erase.mpr ⟨hne12.symm, hw₂D⟩, by simp [vertSector]⟩
          · rw [Finset.mem_biUnion]
            exact ⟨v, Finset.mem_erase.mpr ⟨hvh, hv⟩, by simp [hsec]⟩
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let P : Finset (Fin m) := D.biUnion fun v =>
    match v with
    | .grid _ p _ => {p}
    | _ => ∅
  let Q : Finset (Fin m) := D.biUnion fun v =>
    match v with
    | .grid _ _ q => {q}
    | _ => ∅
  have hP_lt : P.card < (Finset.univ : Finset (Fin m)).card := by
    have h1 : P.card ≤ D.card := by
      calc P.card ≤ ∑ v ∈ D, (match v with | .grid _ p _ => ({p} : Finset (Fin m)) | _ => ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ D, 1 := by
            refine Finset.sum_le_sum fun v _ => ?_
            cases v <;> simp
        _ = D.card := by simp
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hQ_lt : Q.card < (Finset.univ : Finset (Fin m)).card := by
    have h1 : Q.card ≤ D.card := by
      calc Q.card ≤ ∑ v ∈ D, (match v with | .grid _ _ q => ({q} : Finset (Fin m)) | _ => ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ D, 1 := by
            refine Finset.sum_le_sum fun v _ => ?_
            cases v <;> simp
        _ = D.card := by simp
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hP_lt
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hQ_lt
  obtain ⟨w, hwD, hwadj⟩ := hD_dom (.grid i₀ p₀ q₀)
  cases w with
  | root => simp [sharpGraph, sharpAdj] at hwadj
  | hub j =>
    have hij : i₀ = j := hwadj
    subst hij
    exact hi₀ (.hub i₀) hwD rfl
  | grid j p' q' =>
    rcases hwadj with ⟨_, hp | hq⟩
    · subst hp
      exact hp₀ (Finset.mem_biUnion.mpr ⟨.grid j p₀ q', hwD, by simp⟩)
    · subst hq
      exact hq₀ (Finset.mem_biUnion.mpr ⟨.grid j p' q₀, hwD, by simp⟩)

private lemma sharpGraph_deg_root {k m : ℕ} :
    ((sharpGraph k m).neighborFinset .root).card ≤ k := by
  calc ((sharpGraph k m).neighborFinset .root).card
      ≤ (Finset.univ.image (Vert.hub (m := m))).card := by
        refine Finset.card_le_card fun v hv => ?_
        rw [mem_neighborFinset] at hv
        cases v with
        | hub i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        | _ => simp [sharpGraph, sharpAdj] at hv
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

private lemma sharpGraph_deg_hub {k m : ℕ} (i : Fin k) :
    ((sharpGraph k m).neighborFinset (.hub i)).card ≤ 1 + m * m := by
  let S : Finset (Vert k m) :=
    insert .root ((Finset.univ ×ˢ Finset.univ).image fun pq : Fin m × Fin m => Vert.grid i pq.1 pq.2)
  calc ((sharpGraph k m).neighborFinset (.hub i)).card
      ≤ S.card := by
        refine Finset.card_le_card fun v hv => ?_
        rw [mem_neighborFinset] at hv
        cases v with
        | root => exact Finset.mem_insert_self _ _
        | hub _ => simp [sharpGraph, sharpAdj] at hv
        | grid j p q =>
          have hij : i = j := hv
          subst hij
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, q), Finset.mem_univ _, rfl⟩)
    _ ≤ 1 + ((Finset.univ ×ˢ Finset.univ).image fun pq : Fin m × Fin m => Vert.grid i pq.1 pq.2).card :=
        (Finset.card_insert_le _ _).trans (by omega)
    _ ≤ 1 + (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).card :=
        Nat.add_le_add_left Finset.card_image_le 1
    _ = 1 + m * m := by simp

private lemma sharpGraph_deg_grid {k m : ℕ} (i : Fin k) (p q : Fin m) :
    ((sharpGraph k m).neighborFinset (.grid i p q)).card ≤ 1 + 2 * k * m := by
  let S1 : Finset (Vert k m) :=
    (Finset.univ ×ˢ Finset.univ).image fun iq : Fin k × Fin m => Vert.grid iq.1 p iq.2
  let S2 : Finset (Vert k m) :=
    (Finset.univ ×ˢ Finset.univ).image fun ip : Fin k × Fin m => Vert.grid ip.1 ip.2 q
  let S : Finset (Vert k m) := insert (.hub i) (S1 ∪ S2)
  have hsub : (sharpGraph k m).neighborFinset (.grid i p q) ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv
    cases v with
    | root => simp [sharpGraph, sharpAdj] at hv
    | hub j =>
      have hij : i = j := hv
      subst hij
      exact Finset.mem_insert_self _ _
    | grid j p' q' =>
      rcases hv with ⟨_, hp | hq⟩
      · subst hp
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(j, q'), Finset.mem_univ _, rfl⟩))
      · subst hq
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(j, p'), Finset.mem_univ _, rfl⟩))
  have hS1 : S1.card ≤ k * m := (Finset.card_image_le).trans (by simp)
  have hS2 : S2.card ≤ k * m := (Finset.card_image_le).trans (by simp)
  calc ((sharpGraph k m).neighborFinset (.grid i p q)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + 1 := Finset.card_insert_le _ _
    _ ≤ S1.card + S2.card + 1 := Nat.add_le_add_right (Finset.card_union_le S1 S2) 1
    _ ≤ k * m + k * m + 1 := by omega
    _ = 1 + 2 * k * m := by ring

private lemma sharpGraph_maxEdgeNeighborhood_le {k m : ℕ} (hkm : 2 * k ≤ m) :
    maxEdgeNeighborhood (sharpGraph k m) ≤ m * m + 2 * k * m + k + 2 := by
  unfold maxEdgeNeighborhood
  refine Finset.sup_le fun e he => ?_
  have hadj : (sharpGraph k m).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hunion : ((sharpGraph k m).neighborFinset e.1 ∪ (sharpGraph k m).neighborFinset e.2).card ≤
      ((sharpGraph k m).neighborFinset e.1).card + ((sharpGraph k m).neighborFinset e.2).card :=
    Finset.card_union_le _ _
  rcases e with ⟨u, v⟩
  dsimp only at hadj hunion ⊢
  cases u with
  | root =>
    cases v with
    | hub i =>
      have h1 := sharpGraph_deg_root (k := k) (m := m)
      have h2 := sharpGraph_deg_hub (k := k) (m := m) i
      omega
    | _ => simp [sharpGraph, sharpAdj] at hadj
  | hub i =>
    cases v with
    | root =>
      have h1 := sharpGraph_deg_hub (k := k) (m := m) i
      have h2 := sharpGraph_deg_root (k := k) (m := m)
      omega
    | hub _ => simp [sharpGraph, sharpAdj] at hadj
    | grid j p q =>
      have h1 := sharpGraph_deg_hub (k := k) (m := m) i
      have h2 := sharpGraph_deg_grid (k := k) (m := m) j p q
      omega
  | grid i p q =>
    cases v with
    | root => simp [sharpGraph, sharpAdj] at hadj
    | hub j =>
      have h1 := sharpGraph_deg_grid (k := k) (m := m) i p q
      have h2 := sharpGraph_deg_hub (k := k) (m := m) j
      omega
    | grid j p' q' =>
      have h1 := sharpGraph_deg_grid (k := k) (m := m) i p q
      have h2 := sharpGraph_deg_grid (k := k) (m := m) j p' q'
      have hmul : 2 * k * m ≤ m * m := Nat.mul_le_mul_right m hkm
      omega

end SharpConstruction

theorem conjecture255.variants.fixed_total_domination_sharp
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = t ∧
        (t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard := by
  by_cases ht2 : t = 2
  · subst ht2
    refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, ?_, ?_, ?_⟩
    · refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv; exact Reachable.rfl
      · exact Adj.reachable huv
    · have hle : (⊤ : SimpleGraph (Fin 2)).totalDominationNumber ≤ 2 := by
        refine Nat.sInf_le ⟨Finset.univ, fun v => ?_, by simp⟩
        fin_cases v
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩
      have hge : 2 ≤ (⊤ : SimpleGraph (Fin 2)).totalDominationNumber := by
        refine le_csInf ⟨2, Finset.univ, fun v => by fin_cases v <;> [exact ⟨1, by simp, by decide⟩; exact ⟨0, by simp, by decide⟩], by simp⟩ ?_
        rintro n ⟨D, hD, rfl⟩
        obtain ⟨w0, hw0D, hw0⟩ := hD 0
        obtain ⟨w1, hw1D, hw1⟩ := hD 1
        have h01 : (1 : Fin 2) ∈ D := by
          fin_cases w0
          · exact absurd rfl hw0
          · simpa using hw0D
        have h10 : (0 : Fin 2) ∈ D := by
          fin_cases w1
          · simpa using hw1D
          · exact absurd rfl hw1
        have huniv : (Finset.univ : Finset (Fin 2)) ⊆ D := fun x _ => by fin_cases x <;> assumption
        exact (by simp : 2 = (Finset.univ : Finset (Fin 2)).card).trans_le (Finset.card_le_card huniv)
      omega
    · have hM : maxEdgeNeighborhood (⊤ : SimpleGraph (Fin 2)) ≤ 2 := by
        unfold maxEdgeNeighborhood
        refine Finset.sup_le fun _ _ => ?_
        exact (Finset.card_le_univ _).trans (by simp)
      have hecc : ∀ u : Fin 2, (⊤ : SimpleGraph (Fin 2)).eccent u = 1 := by
        intro u
        apply le_antisymm
        · refine iSup_le fun v => ?_
          by_cases huv : u = v
          · subst huv; simp
          · calc (⊤ : SimpleGraph (Fin 2)).edist u v ≤ (Walk.cons huv Walk.nil).length := edist_le _
              _ = 1 := by simp
        · fin_cases u
          · have h1 : (⊤ : SimpleGraph (Fin 2)).edist 0 1 ≠ 0 := fun h0 =>
              absurd (edist_eq_zero_iff.mp h0) (by decide)
            exact le_trans (Order.one_le_iff_ne_zero.mpr h1) (edist_le_eccent (v := 1))
          · have h1 : (⊤ : SimpleGraph (Fin 2)).edist 1 0 ≠ 0 := fun h0 =>
              absurd (edist_eq_zero_iff.mp h0) (by decide)
            exact le_trans (Order.one_le_iff_ne_zero.mpr h1) (edist_le_eccent (v := 0))
      have hrad : (⊤ : SimpleGraph (Fin 2)).radius = 1 := by
        rw [SimpleGraph.radius]; simp [hecc]
      have hcent : (⊤ : SimpleGraph (Fin 2)).center = Set.univ := by
        ext u; simp [SimpleGraph.mem_center_iff, hecc, hrad]
      have hcard : (⊤ : SimpleGraph (Fin 2)).center.ncard = 2 := by
        rw [hcent, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
      have hc2 : (2 : ℝ) < c := by norm_num at hc; linarith
      have hM' : (maxEdgeNeighborhood (⊤ : SimpleGraph (Fin 2)) : ℝ) ≤ 2 := by exact_mod_cast hM
      rw [hcard]
      push_cast
      nlinarith
  · set k : ℕ := t - 1 with hk_def
    have hk2 : 2 ≤ k := by omega
    have htk : t = k + 1 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hc_div : ((k : ℝ) + 1) / (k : ℝ) < c := by
      have h1 : (t : ℝ) = (k : ℝ) + 1 := by exact_mod_cast htk
      rw [h1] at hc
      have h2 : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
      rwa [h2] at hc
    set δ : ℝ := c * (k : ℝ) - ((k : ℝ) + 1) with hδ_def
    have hδ_pos : 0 < δ := by
      have hmul : (k : ℝ) + 1 < c * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hc_div
      linarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (((k : ℝ) + 1) * (3 * (k : ℝ) + 2) / δ)
    let m : ℕ := max m₀ (2 * k + 2)
    have hm_ge : 2 * k + 2 ≤ m := le_max_right _ _
    have hm_gt : ((k : ℝ) + 1) * (3 * (k : ℝ) + 2) / δ < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ (2 * k + 2))
    refine ⟨Vert k m, inferInstance, inferInstance, sharpGraph k m, inferInstance,
      sharpGraph_connected, ?_, ?_⟩
    · have hle := sharpGraph_totalDom_le (k := k) (m := m) hk2
      have hge := sharpGraph_totalDom_ge (k := k) (m := m) hk2 (by omega)
      omega
    · have hM : maxEdgeNeighborhood (sharpGraph k m) ≤ m * m + 2 * k * m + k + 2 :=
        sharpGraph_maxEdgeNeighborhood_le (by omega)
      have hC : (sharpGraph k m).center.ncard = 1 + k + k * m * m :=
        sharpGraph_center_ncard hk2 (by omega)
      have hM' : (maxEdgeNeighborhood (sharpGraph k m) : ℝ) ≤
          (m : ℝ) * m + 2 * k * m + k + 2 := by exact_mod_cast hM
      have hC' : ((sharpGraph k m).center.ncard : ℝ) =
          1 + (k : ℝ) + (k : ℝ) * m * m := by exact_mod_cast hC
      have ht' : (t : ℝ) = (k : ℝ) + 1 := by exact_mod_cast htk
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hc_pos : 0 < c := by nlinarith
      have hδm : ((k : ℝ) + 1) * (3 * (k : ℝ) + 2) < δ * (m : ℝ) := by
        have := (div_lt_iff₀ hδ_pos).mp hm_gt
        linarith
      have hδm2 : ((k : ℝ) + 1) * (2 * (k : ℝ) * m + k + 2) < δ * ((m : ℝ) * m) := by
        have hmul : ((k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (m : ℝ) < δ * (m : ℝ) * (m : ℝ) :=
          mul_lt_mul_of_pos_right hδm (by linarith)
        have hpoly : 2 * (k : ℝ) * m + k + 2 ≤ (3 * (k : ℝ) + 2) * m := by nlinarith
        have hpoly2 : ((k : ℝ) + 1) * (2 * (k : ℝ) * m + k + 2) ≤
            ((k : ℝ) + 1) * (3 * (k : ℝ) + 2) * m := by nlinarith
        linarith
      have hM_mul : ((k : ℝ) + 1) * (maxEdgeNeighborhood (sharpGraph k m) : ℝ) ≤
          ((k : ℝ) + 1) * ((m : ℝ) * m + 2 * k * m + k + 2) :=
        mul_le_mul_of_nonneg_left hM' (by linarith)
      have hck : c * (1 + (k : ℝ) + (k : ℝ) * m * m) =
          c * (1 + (k : ℝ)) + (δ + ((k : ℝ) + 1)) * ((m : ℝ) * m) := by
        rw [hδ_def]; ring
      have hc1k : 0 < c * (1 + (k : ℝ)) := by nlinarith
      rw [hC', ht', hck]
      linarith

end WrittenOnTheWallII.GraphConjecture255
