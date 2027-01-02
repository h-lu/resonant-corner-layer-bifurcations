module
public import Resonant.PhaseCount.Loop

@[expose] public noncomputable section
namespace Corner.PhaseCount
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
variable {q : E k → ℝ} {i : Fin k} {j₀ : Fin 3} {P : PhaseEnergy}

variable {Q : E 2 → ℝ}

theorem middle (h : Energy Q) (hf : (crit Q).Finite) :
    ∃ z ∈ crit Q, ∃ x y, Q x < Q z ∧ Q z < Q y := by
  obtain ⟨a,ha,u,hu,hl⟩ := bottom h hf
  obtain ⟨b,w,hw,hb⟩ := top h hf
  have hle : Q u ≤ Q w :=
    (hl (grid a b) (by rw [grid_x]; exact turn_eq ha)).trans (hb a (Ico_subset_Icc_self ha))
  have hn : ¬regularBand Q (Q u) (Q w) := by
    intro hr
    obtain ⟨D,hc,he,hd⟩ := h.deform hr hle
    obtain ⟨s,hs,hz⟩ := transverse D hc he b ha
    exact (hl _ hz).not_gt (hd _ (hb s hs))
  unfold regularBand at hn
  push Not at hn
  obtain ⟨z,hz,hg⟩ := hn
  obtain ⟨x,_,hx⟩ := h.minimum
  obtain ⟨y,_,hy⟩ := h.maximum
  refine ⟨rep z,⟨rep_mem z,(gradient_rep h.periods _).trans hg⟩,x,y,?_⟩
  rw [wrap h.periods]
  constructor
  · by_contra! ha
    exact hu (lower (fun v => hz.1.trans (ha.trans (hx v))))
  by_contra! hb
  exact hw (upper (fun v => (hy v).trans (hb.trans hz.2)))

theorem three (h : Energy Q) (hf : (crit Q).Finite) : 3 ≤ (crit Q).ncard := by
  obtain ⟨x,hx,hl⟩ := h.minimum
  obtain ⟨y,hy,hu⟩ := h.maximum
  obtain ⟨z,hz,u,w,h₁,h₂⟩ := middle h hf
  have ha : Q x < Q z := (hl u).trans_lt h₁
  have hb : Q z < Q y := h₂.trans_le (hu w)
  have hne : x ≠ y := ne_of_apply_ne Q (ha.trans hb).ne
  have hz' : z ∉ ({x,y} : Set (E 2)) := by
    rw [mem_insert_iff,mem_singleton_iff]
    exact not_or.mpr ⟨ne_of_apply_ne Q ha.ne',ne_of_apply_ne Q hb.ne⟩
  have he : ({z,x,y} : Set (E 2)).ncard = 3 := by
    rw [ncard_insert_of_notMem hz',ncard_pair hne]
  exact he.symm.trans_le (ncard_le_ncard
    (insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy))) hf)

end Corner.PhaseCount
