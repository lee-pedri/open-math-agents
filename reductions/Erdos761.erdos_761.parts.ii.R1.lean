import FormalConjectures.ErdosProblems.«761»

-- Reduction Erdos761.erdos_761.parts.ii.R1 of Erdős Problem 761 — ii
-- Credit: @lee-pedri
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos761_erdos_761_parts_ii_R1

def H1 : Prop :=
  ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (m : ℕ∞) ≤ G.cochromaticNumber →
      ∃ H : G.Subgraph, (3 : ℕ∞) ≤ Erdos761.dichromaticNumber H.coe

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (m : ℕ∞) ≤ G.cochromaticNumber →
      ∃ H : G.Subgraph, (k : ℕ∞) ≤ Erdos761.dichromaticNumber H.coe

lemma cocolorable_of_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h : G.Colorable n) : G.Cocolorable n := by
  obtain ⟨c⟩ := h
  refine ⟨c, fun i => Or.inl ?_⟩
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  intro huv
  exact c.valid huv (hu.trans hv.symm)

lemma cochromaticNumber_le_of_cocolorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h : G.Cocolorable n) : G.cochromaticNumber ≤ n :=
  iInf₂_le n h

lemma dicolorable_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} (h : Erdos761.Dicolorable G k) :
    Erdos761.Dicolorable G' k := by
  intro D' hD'
  let D : Digraph V := ⟨fun u v => D'.Adj (e u) (e v)⟩
  have hD : D.IsOrientation G := by
    refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
    · exact (e.map_adj_iff).mp (hD'.1 _ _ huv)
    · exact hD'.2 _ _ ((e.map_adj_iff).mpr huv)
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun w => c (e.symm w), fun i => ?_⟩
  intro w hw
  have htrans : Relation.TransGen (fun a b : V => a ∈ {v | c v = i} ∧ b ∈ {v | c v = i} ∧ D.Adj a b)
      (e.symm w) (e.symm w) := by
    have hmap : ∀ {x y : W},
        Relation.TransGen (fun a b : W => a ∈ {v | c (e.symm v) = i} ∧ b ∈ {v | c (e.symm v) = i} ∧ D'.Adj a b) x y →
        Relation.TransGen (fun a b : V => a ∈ {v | c v = i} ∧ b ∈ {v | c v = i} ∧ D.Adj a b) (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | single h1 =>
        refine Relation.TransGen.single ⟨h1.1, h1.2.1, ?_⟩
        simpa [D] using h1.2.2
      | tail _ h1 ih =>
        refine Relation.TransGen.tail ih ⟨h1.1, h1.2.1, ?_⟩
        simpa [D] using h1.2.2
    exact hmap hw
  exact hc i (e.symm w) htrans

lemma dichromaticNumber_le_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : Erdos761.dichromaticNumber G' ≤ Erdos761.dichromaticNumber G := by
  refine le_iInf₂ fun k hk => ?_
  exact Erdos761.dichromaticNumber_le (dicolorable_congr e hk)

lemma cocolorable_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {n : ℕ} (h : G.Cocolorable n) : G'.Cocolorable n := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun w => c (e.symm w), fun i => ?_⟩
  rcases hc i with hbot | htop
  · left
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    have h1 : ¬ (SimpleGraph.induce {v | c v = i} G).Adj ⟨e.symm u, hu⟩ ⟨e.symm v, hv⟩ := by
      rw [hbot]; simp
    simpa [← e.symm.map_adj_iff] using h1
  · right
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    have h1 : (SimpleGraph.induce {v | c v = i} G).Adj ⟨e.symm u, hu⟩ ⟨e.symm v, hv⟩ ↔ e.symm u ≠ e.symm v := by
      rw [htop]
      simp [Subtype.ext_iff]
    simpa [← e.symm.map_adj_iff, e.symm.injective.eq_iff] using h1

lemma cochromaticNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.cochromaticNumber = G'.cochromaticNumber := by
  apply le_antisymm
  · refine le_iInf₂ fun n hn => ?_
    exact cochromaticNumber_le_of_cocolorable (cocolorable_congr e.symm hn)
  · refine le_iInf₂ fun n hn => ?_
    exact cochromaticNumber_le_of_cocolorable (cocolorable_congr e hn)

lemma cycle_three_le_length {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) : 3 ≤ p.length := by
  by_contra hlt
  have hle : p.length ≤ 2 := by omega
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj p1 =>
    cases p1 with
    | nil => exact G.loopless.irrefl _ hadj
    | cons hadj2 p2 =>
      cases p2 with
      | nil =>
        have hed := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_singleton, Sym2.eq_swap, not_true_eq_false, false_and] at hed
      | cons _ _ =>
        simp [SimpleGraph.Walk.length_cons] at hle

lemma dichromaticNumber_cycle_ge_two {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) :
    (2 : ℕ∞) ≤ Erdos761.dichromaticNumber p.toSubgraph.coe := by
  have hlen : 3 ≤ p.length := cycle_three_le_length hp
  refine le_iInf₂ fun k hk => ?_
  by_contra hlt
  have hk1 : k ≤ 1 := by
    have : (k : ℕ∞) < 2 := lt_of_not_ge hlt
    exact Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp this)
  have h0_mem : v ∈ p.toSubgraph.verts := by
    rw [SimpleGraph.Walk.mem_verts_toSubgraph]
    exact p.start_mem_support
  let H := p.toSubgraph
  let D : Digraph H.verts := ⟨fun a b => ∃ i < p.length, a.1 = p.getVert i ∧ b.1 = p.getVert (i + 1)⟩
  have hD : D.IsOrientation H.coe := by
    refine ⟨fun a b ⟨i, hi, ha, hb⟩ => ?_, fun a b hab => ?_⟩
    · have he : s(a.1, b.1) ∈ H.edgeSet := by
        rw [SimpleGraph.Walk.mem_edges_toSubgraph, ha, hb, List.mem_iff_getElem]
        refine ⟨i, by simpa [SimpleGraph.Walk.length_edges] using hi, ?_⟩
        exact SimpleGraph.Walk.getElem_edges (p := p) (by simpa [SimpleGraph.Walk.length_edges] using hi)
      exact he
    · refine ⟨fun ⟨i, hi, ha, hb⟩ ⟨j, hj, hb', ha'⟩ => ?_, ?_⟩
      · have hi' : i < p.edges.length := by simpa [SimpleGraph.Walk.length_edges] using hi
        have hj' : j < p.edges.length := by simpa [SimpleGraph.Walk.length_edges] using hj
        have heq : p.edges[i] = p.edges[j] := by
          rw [SimpleGraph.Walk.getElem_edges (p := p), SimpleGraph.Walk.getElem_edges (p := p),
            ← ha, ← hb, ← ha', ← hb', Sym2.eq_swap]
        have hij : i = j := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hp.edges_nodup) heq : (⟨i, hi'⟩ : Fin p.edges.length) = ⟨j, hj'⟩)
        subst hij
        have hloop : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
        rw [← ha, ← ha'] at hloop
        exact G.loopless.irrefl _ hloop
      · intro hnba
        have he : s(a.1, b.1) ∈ p.edges := by
          rw [← SimpleGraph.Walk.mem_edges_toSubgraph]
          exact hab
        rw [List.mem_iff_getElem] at he
        obtain ⟨i, hi', hget⟩ := he
        have hi : i < p.length := by simpa [SimpleGraph.Walk.length_edges] using hi'
        rw [SimpleGraph.Walk.getElem_edges (p := p)] at hget
        rcases Sym2.eq_iff.mp hget with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, hi, h1.symm, h2.symm⟩
        · exact False.elim (hnba ⟨i, hi, h1.symm, h2.symm⟩)
  obtain ⟨c, hc⟩ := hk D hD
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · exact Fin.elim0 (c ⟨v, h0_mem⟩)
  · have hreach : ∀ t : ℕ, 1 ≤ t → t ≤ p.length →
        Relation.TransGen (fun a b : H.verts => a ∈ {x | c x = 0} ∧ b ∈ {x | c x = 0} ∧ D.Adj a b)
          ⟨v, h0_mem⟩ ⟨p.getVert t, (SimpleGraph.Walk.mem_verts_toSubgraph p).mpr (p.getVert_mem_support t)⟩ := by
      intro t ht1 htle
      induction t with
      | zero => omega
      | succ k ih =>
        have hklt : k < p.length := by omega
        have hk_mem : p.getVert k ∈ H.verts :=
          (SimpleGraph.Walk.mem_verts_toSubgraph p).mpr (p.getVert_mem_support k)
        have hsucc_mem : p.getVert (k + 1) ∈ H.verts :=
          (SimpleGraph.Walk.mem_verts_toSubgraph p).mpr (p.getVert_mem_support (k + 1))
        have hadj : D.Adj ⟨p.getVert k, hk_mem⟩ ⟨p.getVert (k + 1), hsucc_mem⟩ :=
          ⟨k, hklt, rfl, rfl⟩
        have hc0 : ∀ x : H.verts, c x = 0 := fun x => Fin.eq_zero (c x)
        by_cases hk0 : k = 0
        · subst hk0
          have hv0 : p.getVert 0 = v := p.getVert_zero
          refine Relation.TransGen.single ⟨hc0 _, hc0 _, ?_⟩
          refine ⟨0, hklt, hv0.symm, rfl⟩
        · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
          exact Relation.TransGen.tail (ih hk1' (by omega)) ⟨hc0 _, hc0 _, hadj⟩
    have hcycle0 := hreach p.length (by omega) le_rfl
    have hlenv : p.getVert p.length = v := p.getVert_length
    have hpt : (⟨p.getVert p.length, (SimpleGraph.Walk.mem_verts_toSubgraph p).mpr
        (p.getVert_mem_support p.length)⟩ : H.verts) = ⟨v, h0_mem⟩ := Subtype.ext hlenv
    rw [hpt] at hcycle0
    exact hc 0 ⟨v, h0_mem⟩ hcycle0

theorem main : H1 → H2 → type_of% @Erdos761.erdos_761.parts.ii := by
  intro h1 h2 k
  rcases Nat.lt_trichotomy k 3 with hk3 | rfl | hk3
  · interval_cases k
    · exact ⟨0, fun V _ G _ => ⟨⊤, bot_le⟩⟩
    · refine ⟨1, fun V _ G hG => ?_⟩
      have hne : Nonempty V := by
        by_contra hempty
        have : IsEmpty V := not_nonempty_iff.mp hempty
        have hc0 : G.Cocolorable 0 := ⟨fun x => isEmptyElim x, fun i => Fin.elim0 i⟩
        have hle0 : G.cochromaticNumber ≤ 0 := cochromaticNumber_le_of_cocolorable hc0
        have := le_trans hG hle0
        simp at this
      obtain ⟨v0⟩ := hne
      let H : G.Subgraph :=
        { verts := {v0}
          Adj := fun _ _ => False
          adj_sub := fun h => False.elim h
          edge_vert := fun h => False.elim h
          symm := ⟨fun _ _ h => False.elim h⟩ }
      refine ⟨H, le_iInf₂ fun d hd => ?_⟩
      by_contra hlt
      have hd0 : d = 0 := by
        have : (d : ℕ∞) < 1 := lt_of_not_ge hlt
        exact Nat.lt_one_iff.mp (WithTop.coe_lt_coe.mp this)
      subst hd0
      let D : Digraph H.verts := ⟨fun _ _ => False⟩
      have hD : D.IsOrientation H.coe :=
        ⟨fun _ _ h => False.elim h, fun _ _ hab => False.elim hab⟩
      obtain ⟨c, _⟩ := hd D hD
      exact Fin.elim0 (c ⟨v0, rfl⟩)
    · refine ⟨3, fun V _ G hG => ?_⟩
      have hnot : ¬ G.IsAcyclic := by
        intro hacyc
        have hcol2 : G.Colorable 2 := hacyc.colorable_two
        have hco2 : G.Cocolorable 2 := cocolorable_of_colorable hcol2
        have hle2 : G.cochromaticNumber ≤ 2 := cochromaticNumber_le_of_cocolorable hco2
        have := le_trans hG hle2
        norm_num at this
      simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnot
      obtain ⟨v, p, hp⟩ := hnot
      exact ⟨p.toSubgraph, dichromaticNumber_cycle_ge_two hp⟩
  · obtain ⟨m, hm⟩ := h1
    refine ⟨m, fun V _ G hG => ?_⟩
    obtain ⟨n, ⟨e0⟩⟩ := Finite.exists_equiv_fin V
    let G' : SimpleGraph (Fin n) := G.comap e0.symm
    let iso : G ≃g G' :=
      { toEquiv := e0
        map_rel_iff' := fun {a b} => by simp [G'] }
    have hG' : (m : ℕ∞) ≤ G'.cochromaticNumber := by
      rwa [← cochromaticNumber_eq_of_iso iso]
    obtain ⟨H', hH'⟩ := hm n G' hG'
    let H : G.Subgraph := H'.comap iso.toHom
    have eH : H.coe ≃g H'.coe :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ => ⟨iso v, hv⟩
            invFun := fun ⟨w, hw⟩ => ⟨iso.symm w, by simpa [H] using hw⟩
            left_inv := fun ⟨v, _⟩ => by simp
            right_inv := fun ⟨w, _⟩ => by simp }
        map_rel_iff' := fun {a b} =>
          ⟨fun h => ⟨(iso.map_adj_iff).mp (H'.adj_sub h), h⟩, fun h => h.2⟩ }
    exact ⟨H, le_trans hH' (dichromaticNumber_le_of_iso eH)⟩
  · obtain ⟨m, hm⟩ := h2 k (by omega)
    refine ⟨m, fun V _ G hG => ?_⟩
    obtain ⟨n, ⟨e0⟩⟩ := Finite.exists_equiv_fin V
    let G' : SimpleGraph (Fin n) := G.comap e0.symm
    let iso : G ≃g G' :=
      { toEquiv := e0
        map_rel_iff' := fun {a b} => by simp [G'] }
    have hG' : (m : ℕ∞) ≤ G'.cochromaticNumber := by
      rwa [← cochromaticNumber_eq_of_iso iso]
    obtain ⟨H', hH'⟩ := hm n G' hG'
    let H : G.Subgraph := H'.comap iso.toHom
    have eH : H.coe ≃g H'.coe :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ => ⟨iso v, hv⟩
            invFun := fun ⟨w, hw⟩ => ⟨iso.symm w, by simpa [H] using hw⟩
            left_inv := fun ⟨v, _⟩ => by simp
            right_inv := fun ⟨w, _⟩ => by simp }
        map_rel_iff' := fun {a b} =>
          ⟨fun h => ⟨(iso.map_adj_iff).mp (H'.adj_sub h), h⟩, fun h => h.2⟩ }
    exact ⟨H, le_trans hH' (dichromaticNumber_le_of_iso eH)⟩

end OMA.R_Erdos761_erdos_761_parts_ii_R1
