module
public import Resonant.RayEnergy.Smooth

@[expose] public noncomputable section
namespace Corner.RayEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}


def path (P : Cluster.System B k) (r : ℝ) (ξ : E k) (t : ℝ) := P.wR r (t • ξ)
def forcing (P : Cluster.System B k) (r : ℝ) (ξ : E k) (t : ℝ) :=
  P.error + path P r ξ t ^ 2

def waveJet (P : Cluster.System B k) (r : ℝ) (ξ : E k) (n : ℕ) :=
  iteratedDeriv n (path P r ξ) 0
def sourceJet (P : Cluster.System B k) (r : ℝ) (ξ : E k) (n : ℕ) :=
  iteratedDeriv n (forcing P r ξ) 0

lemma through {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {F : ℝ → X}
    (h : ContDiffAt ℝ ∞ F 0) (n : ℕ) :
    iteratedDeriv n (fun t => A (F t)) 0 = A (iteratedDeriv n F 0) := by
  change iteratedDeriv n (A ∘ F) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_left h (by simp)]
  rfl

def RealPath (P : Cluster.System B k) (r : ℝ) (ξ : E k) :=
  ∀ᶠ t : ℝ in 𝓝 0, P.RealAt r (t • ξ)

lemma along (H : AtChart β U c h u p I T D a s A₀ 0 R) (hr : 0 < R) (ξ : E k) :
    RealPath (A₀.sys 0) A₀.scale ξ := by
  have hh : ContinuousAt (fun t : ℝ => t • ξ) 0 := continuousAt_id.smul continuousAt_const
  exact (hh.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0:ℝ) • ξ‖ < R))).mono
    fun _ ht => H.presented.real _ ht

namespace RealPath

variable (H : RealPath P₀ r ξ)
include H

lemma regular : ContDiffAt ℝ ∞ (path P₀ r ξ) 0 :=
  (H.self_of_nhds.waveR.of_le le_top).comp (f := fun t : ℝ => t • ξ) 0
    (contDiffAt_id.smul contDiffAt_const)

lemma smooth : ContDiffAt ℝ ∞ (forcing P₀ r ξ) 0 :=
  contDiffAt_const.add (H.regular.pow 2)

lemma fixed (n : ℕ) :
    waveJet P₀ r ξ n + P₀.inv (sourceJet P₀ r ξ n) = if n = 1 then P₀.frame ξ else 0 := by
  have he : (fun t => path P₀ r ξ t + P₀.inv (forcing P₀ r ξ t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => t • P₀.frame ξ) := H.mono fun t h => h.fixed.trans (map_smul _ t ξ)
  have hd := he.iteratedDeriv_eq n
  have hi : ContDiffAt ℝ ∞ (fun t => P₀.inv (forcing P₀ r ξ t)) 0 := P₀.inv.contDiff.contDiffAt.comp _ H.smooth
  rw [iteratedDeriv_fun_add (H.regular.of_le (by simp)) (hi.of_le (by simp)),
    iteratedDeriv_smul_const contDiffAt_id,iteratedDeriv_fun_id_zero] at hd
  change waveJet P₀ r ξ n + iteratedDeriv n (fun t => P₀.inv (forcing P₀ r ξ t)) 0 = _ at hd
  rw [through P₀.inv H.smooth] at hd
  simpa [ite_smul,sourceJet] using hd

end RealPath

end Corner.RayEnergy
