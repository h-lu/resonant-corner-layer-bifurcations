module
public import Resonant.Diameter.Focus
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}

lemma closed_span (n : ℕ) (R : ℝ) :
    IsClosed {K : Compacts (E n) | Span (K : Set (E n)) R} := by
  let T := {p : E n × E n | dist p.1 p.2 ≤ R}
  have hT : IsClosed T := isClosed_le continuous_dist continuous_const
  have hc : Continuous fun K : Compacts (E n) => K ×ˢ K :=
    Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have he : {K : Compacts (E n) | Span (K : Set (E n)) R} =
      (fun K => K ×ˢ K) ⁻¹' {P : Compacts (E n × E n) | ↑P ⊆ T} := by
    ext K
    simp only [mem_ofPred_eq,mem_preimage,Compacts.coe_prod]
    constructor
    · rintro h ⟨x,y⟩ ⟨hx,hy⟩
      exact h x hx y hy
    intro h x hx y hy
    exact @h (x,y) ⟨hx,hy⟩
  rw [he]
  exact (Compacts.isClosed_subsets_of_isClosed hT).preimage hc

lemma upper (hs : IsClosed S) :
    UpperSemicontinuous fun K : Compacts (E n) => volume ((K : Set (E n)) ∩ S) := by
  intro K b h
  obtain ⟨O,ho,hO,hb⟩ := Set.exists_isOpen_lt_of_lt _ b h
  have hk : (K : Set (E n)) ⊆ O ∪ Sᶜ := by
    intro x hx
    by_cases he : x ∈ S
    · exact Or.inl (ho ⟨hx,he⟩)
    exact Or.inr he
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen (hO.union hs.isOpen_compl)).mem_nhds
    (show K ∈ _ from hk)] with L hL
  exact lt_of_le_of_lt (measure_mono fun _ hx =>
    (hL hx.1).elim id fun hn => (hn hx.2).elim) hb

lemma maximum (hk : IsCompact K) (hd : Span K (2*r)) :
    ∃ L : Set (E n), IsCompact L ∧ Span L (2*r) ∧ volume K ≤ volume L ∧
      ∀ M : Mirror n, volume (M.polar L ∩ closedBall 0 r) ≤ volume (L ∩ closedBall 0 r) := by
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  let A := {L : Compacts (E n) | ↑L ⊆ closedBall (0:E n) R} ∩
    {L : Compacts (E n) | Span (L : Set (E n)) (2*r)} ∩
    {L : Compacts (E n) | volume K ≤ volume (L : Set (E n))}
  have hu : UpperSemicontinuous fun L : Compacts (E n) => volume (L : Set (E n)) := by
    simpa only [inter_univ] using upper (isClosed_univ (X := E n))
  have ha : IsCompact A := ((Compacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall _ _)).inter_right (closed_span n _)).inter_right
      (hu.isClosed_preimage (volume K))
  obtain ⟨L,⟨⟨hl,hD⟩,hv⟩,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show A.Nonempty from ⟨⟨K,hk⟩,⟨hR,hd⟩,le_refl (volume K)⟩) ha
    ((upper (isClosed_closedBall (x := (0:E n)) (ε := r))).upperSemicontinuousOn A)
  change volume K ≤ volume (L : Set (E n)) at hv
  refine ⟨↑L,L.isCompact,hD,hv,fun M => ?_⟩
  exact hm (show (⟨_,M.compact L.isCompact⟩ : Compacts (E n)) ∈ A from
    ⟨⟨M.contained hl,M.span hD⟩,hv.trans (M.volume_le L.isCompact.isClosed)⟩)

theorem isodiametric (hk : IsCompact K) (hd : Span K (2*r)) (hr : 0 < r) :
    volume K ≤ volume (closedBall (0:E n) r) := by
  obtain ⟨L,hl,hD,hv,hm⟩ := maximum hk hd
  by_contra! hn
  obtain ⟨M,h⟩ := better hl hD hr (hn.trans_le hv)
  exact h.not_ge (hm M)


end Corner.Diameter
