module
public import Resonant.PhaseAtlas.Complete

@[expose] public noncomputable section
namespace Corner.CircleNormal
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}
open CircleFrame PhaseFiber PhaseAtlas RootAnnulus
variable {v u₀ : E 1} {W₀ F₀ G₀ : E 2 → E 2} {Φ₀ : E 2 → ℝ} {γ : E 1 → E 1}

def proj (θ : E 1) : E 2 →L[ℝ] E 1 :=
  line.symm.toContinuousLinearMap.comp (innerSL ℝ (dir θ))

lemma proj_line (θ : E 1) (x : E 2) : line (proj θ x) = ⟪dir θ,x⟫ :=
  line.apply_symm_apply _

lemma pair (θ : E 1) (x : E 2) (v : E 1) : ⟪proj θ x,v⟫ = ⟪x,normal θ v⟫ := by
  rw [CircleFrame.inner,proj_line,normal_apply,real_inner_smul_right,real_inner_comm x,mul_comm]

def circle (R : ℝ) : PhaseFiber.Family 2 1 1 where
  center θ := R • dir θ
  inc := normal
  proj := proj
  iso := isometry
  dual := pair
  sc := (contDiff_const (c := R)).smul CircleFrame.smooth
  si := (line.contDiff.comp contDiff_snd).smul (CircleFrame.smooth.comp contDiff_fst)
  sp := line.symm.contDiff.comp ((CircleFrame.smooth.comp contDiff_fst).inner ℝ contDiff_snd)
  pc i θ := by simp only [shift_eq,periodic θ]
  pi i θ := by rw [shift_eq,normal,periodic,normal]
  pp i θ := by rw [shift_eq,proj,periodic,proj]

lemma formula (R : ℝ) (θ v : E 1) : (circle R).point θ v = (R+line v) • dir θ :=
  (add_smul R (line v) (dir θ)).symm

lemma size (h : 0 < R) (θ : E 1) : ‖(circle R).center θ‖ = R := by
  change ‖R • dir θ‖ = R
  rw [norm_smul,norm_dir,mul_one,Real.norm_of_nonneg h.le]

lemma positive_offset (hv : ‖v‖ < R) : 0 < R + line v := by
  rw [length,abs_lt] at hv
  linarith [hv.1]

lemma unique (ht : Fundamental θ) (hf : Fundamental φ) (hv : ‖v‖ < R) (hu : ‖u₀‖ < R)
    (he : (circle R).point θ v = (circle R).point φ u₀) :
    θ = φ ∧ v = u₀ := by
  rw [formula,formula] at he
  obtain ⟨h₁,h₂⟩ := distinct ht hf (positive_offset hv) (positive_offset hu) he
  exact ⟨h₁,line.injective (add_left_cancel h₂)⟩

end Corner.CircleNormal
