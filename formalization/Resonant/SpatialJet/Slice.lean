module
public import Resonant.RadialJet.Plane

@[expose] public noncomputable section
namespace Corner.SpatialJet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}

lemma restrictAt (D : Y₁ →L[ℝ] Y₂) {f : Y₂ → E k}
    (hf : ContDiffAt ℝ ∞ f (D z₃)) (n : ℕ) :
    iteratedFDeriv ℝ n (f ∘ D) z₃ =
      (iteratedFDeriv ℝ n f (D z₃)).compContinuousLinearMap (fun _ => D) := by
  obtain ⟨u,hu,hd⟩ := hf.contDiffOn (show (n:ℕ∞ω) ≤ ∞ by simp) (by simp)
  obtain ⟨V,hvu,hV,hx⟩ := _root_.mem_nhds_iff.mp hu
  have hp := hV.preimage D.continuous
  have h := D.iteratedFDerivWithin_comp_right (hd.mono hvu) hV.uniqueDiffOn hp.uniqueDiffOn
    (x := z₃) hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hp hx,iteratedFDerivWithin_of_isOpen n hV hx] at h
  exact h

def insert (k : ℕ) := ContinuousLinearMap.inr ℝ ℝ (E k)

lemma spatial (hf : ContDiffAt ℝ ∞ (Function.uncurry W₁) (t,ξ)) (n : ℕ) :
    iteratedFDeriv ℝ n (W₁ t) ξ = (iteratedFDeriv ℝ n (Function.uncurry W₁)
      (t,ξ)).compContinuousLinearMap (fun _ => insert k) := by
  let f := Function.uncurry W₁
  have he : W₁ t = (fun z => f ((t,0) + z)) ∘ insert k := by
    ext1 y
    simp [insert,f]
  have hx : (t,0) + insert k ξ = (t,ξ) := by simp [insert]
  have hd : ContDiffAt ℝ ∞ (fun z => f ((t,0) + z)) (insert k ξ) := by
    have h : ContDiffAt ℝ ∞ f ((t,0) + insert k ξ) := hx.symm ▸ hf
    exact h.comp _ (contDiffAt_const.add contDiffAt_id)
  rw [he,restrictAt (insert k) hd,iteratedFDeriv_comp_add_left,hx]

lemma difference (hf : ContDiffAt ℝ ∞ (Function.uncurry W₁) (t,ξ))
    (hg : ContDiffAt ℝ ∞ (Function.uncurry W₁) (s,η)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (W₁ t) ξ - iteratedFDeriv ℝ n (W₁ s) η‖ ≤
      ‖iteratedFDeriv ℝ n (Function.uncurry W₁) (t,ξ) -
        iteratedFDeriv ℝ n (Function.uncurry W₁) (s,η)‖ := by
  rw [spatial hf,spatial hg]
  let A := iteratedFDeriv ℝ n (Function.uncurry W₁) (t,ξ) -
        iteratedFDeriv ℝ n (Function.uncurry W₁) (s,η)
  change ‖A.compContinuousLinearMap (fun _ => insert k)‖ ≤ ‖A‖
  refine (A.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (E k))


lemma jets (hc : Convex ℝ O) (hs : ∀ z ∈ O, ContDiffAt ℝ ∞ f₅ z)
    (hb : ∀ z ∈ O, ‖iteratedFDeriv ℝ (n+1) f₅ z‖ ≤ a)
    (hx : z₃ ∈ O) (hy : z₄ ∈ O) :
    ‖iteratedFDeriv ℝ n f₅ z₄ - iteratedFDeriv ℝ n f₅ z₃‖ ≤ a * ‖z₄-z₃‖ := by
  exact hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => ((hs z hz).of_le (show ((n+1:ℕ):ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv (m := n)
      (by exact_mod_cast Nat.lt_succ_self n))
    (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hb z hz) hx hy

lemma gain (hf : ∀ x : Y₁, ‖x‖ ≤ r → ContDiffAt ℝ ∞ f₅ x)
    (hb : ∀ x : Y₁, ‖x‖ ≤ ‖z₃‖ → ‖iteratedFDeriv ℝ (n+1) f₅ x‖ ≤ a)
    (hx : ‖z₃‖ ≤ r) :
    ‖iteratedFDeriv ℝ n f₅ z₃‖ ≤ ‖iteratedFDeriv ℝ n f₅ 0‖ + a * ‖z₃‖ := by
  have h := jets (n := n) (a := a) (f₅ := f₅) (convex_closedBall 0 ‖z₃‖)
    (fun z hz => hf z (le_trans (by simpa using hz) hx))
    (fun z hz => hb z (by simpa using hz)) (mem_closedBall_self (norm_nonneg _))
    (show z₃ ∈ closedBall 0 ‖z₃‖ by simp)
  rw [sub_zero] at h
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; gcongr)


end Corner.SpatialJet
