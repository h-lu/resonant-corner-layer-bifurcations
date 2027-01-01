module
public import Resonant.PhaseCount.Drop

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

def grid (s t : ℝ) := (EuclideanSpace.single 0 s + EuclideanSpace.single 1 t : E 2)

lemma grid_x : grid s t 0 = s := by simp [grid]
lemma grid_y : grid s t 1 = t := by simp [grid]

lemma line (t : ℝ) : Continuous (fun s => grid s t) := by
  have he (s : ℝ) : grid s t = s • grid 1 0 + grid 0 t := by
    ext i
    fin_cases i <;> simp [grid]
  exact (continuous_id.smul (continuous_const (y := grid 1 0)) |>.add
    (continuous_const (y := grid 0 t))).congr fun s => (he s).symm

lemma join : grid period t = grid 0 t + axis 0 := by
  ext i
  fin_cases i <;> simp [grid,axis]

lemma transverse (D : E 2 → E 2) (hd : Continuous D)
    (he : ∀ x i, D (x + axis i) = D x + axis i) (t : ℝ) (ha : a ∈ Ico 0 period) :
    ∃ z ∈ Icc (0:ℝ) period, turn (D (grid z t) 0) = a := by
  let X := fun z => D (grid z t) 0
  have hc : Continuous X := (EuclideanSpace.proj 0).continuous.comp (hd.comp (line t))
  have hb : X period = X 0 + period := by
    unfold X
    rw [join,he]
    simp [axis]
  let y := toIcoMod pos (X 0) a
  have hy : y ∈ Icc (X 0) (X period) := by
    rw [hb]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico pos _ _)
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc pos.le hc.continuousOn hy
  refine ⟨z,hz,?_⟩
  change turn (X z) = a
  rw [heq, turn, toIcoMod_toIcoMod]
  exact turn_eq ha

variable {Q : E 2 → ℝ}

def wall (a : ℝ) := box 2 ∩ {x | x 0 = a}

lemma grid_zero (ha : a ∈ Ico 0 period) : grid a 0 ∈ wall a := by
  refine ⟨fun i => ?_,grid_x⟩
  fin_cases i
  · exact grid_x.symm ▸ Ico_subset_Icc_self ha
  · simp [grid,pos.le]

lemma compact_wall (a : ℝ) : IsCompact (wall a) :=
  compact_box.inter_right (isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const)

lemma bottom (h : Energy Q) (hf : (crit Q).Finite) :
    ∃ a ∈ Ico (0:ℝ) period, ∃ x, gradient Q x ≠ 0 ∧
      ∀ y, turn (y 0) = a → Q x ≤ Q y := by
  obtain ⟨a,ha,hg⟩ := h.avoid hf 0
  obtain ⟨x,hx,hl⟩ := (compact_wall _).exists_isMinOn ⟨_,grid_zero ha⟩
    h.smooth.continuous.continuousOn
  have he : x 0 = a := hx.2
  refine ⟨a,ha,x,hg x (by rw [he]; exact turn_eq ha),fun y hy => ?_⟩
  rw [← wrap h.periods y]
  exact hl (show rep y ∈ wall a from ⟨cell_sub (rep_mem y),hy⟩)

lemma top (h : Energy Q) (hf : (crit Q).Finite) :
    ∃ b : ℝ, ∃ x, gradient Q x ≠ 0 ∧
      ∀ s ∈ Icc (0:ℝ) period, Q (grid s b) ≤ Q x := by
  obtain ⟨b,hb,hg⟩ := h.avoid hf 1
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pos.le)
    (h.smooth.continuous.comp (line b)).continuousOn
  exact ⟨b,grid s b,hg _ (by rw [grid_y]; exact turn_eq hb),fun _ ht => hs ht⟩

end Corner.PhaseCount
