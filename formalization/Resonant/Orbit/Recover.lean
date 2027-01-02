module
public import Resonant.Orbit.Evaluate

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}

variable {φ ψ : Plane → ℂ}

def component (w y : H) (p : Plane) := ⟪w,translate p y⟫_ℂ

lemma component_cont (hy : Smooth y) (w : H) : Continuous (component w y) :=
  continuous_const.inner (translate_smooth hy).continuous

lemma component_z (hy : Smooth y) (w : H) (z x : ℝ) :
    HasDerivAt (fun t => component w y (t,x)) (component w (grad (1,0) y) (z,x)) z :=
  ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (grad_z hy z x)

lemma component_x (hy : Smooth y) (w : H) (z x : ℝ) :
    HasDerivAt (fun t => component w y (z,t)) (component w (grad (0,1) y) (z,x)) x :=
  ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (grad_x hy z x)

def reconstruct (y : H) : Wave :=
  (mean (fun _ => 1) y + mean coefficientX (grad (0,1) y)) +
  (mean coefficientZ (grad (1,0) y) + mean (coefficientX * coefficientZ) (grad (0,1) (grad (1,0) y)))

lemma reconstructed (hy : Smooth y) : rapidWave (reconstruct y) :=
  add_rapid (add_rapid (mean_rapid continuous_const hy)
    (mean_rapid coeffX_cont (hy.grad _)))
    (add_rapid (mean_rapid coeffZ_cont (hy.grad _))
      (mean_rapid (coeffX_cont.mul coeffZ_cont) ((hy.grad _).grad _)))

lemma rep_add (hf : rapidWave f) (hg : rapidWave g) :
    rep (f+g) = rep f + rep g := ((read (mem hf)).add (read (mem hg))).val.symm

lemma reconstruct_test (hy : Smooth y) (hf : rapidWave f) :
    ⟪rep f,rep (reconstruct y)⟫_ℂ = ⟪rep f,y⟫_ℂ := by
  have hz := hy.grad (1,0)
  have hx := hy.grad (0,1)
  have hzx := hz.grad (0,1)
  have hr := mean_rapid (φ := fun _ => 1) continuous_const hy
  have hs := mean_rapid coeffX_cont hx
  have ht := mean_rapid coeffZ_cont hz
  have hu := mean_rapid (coeffX_cont.mul coeffZ_cont) hzx
  rw [reconstruct,rep_add (add_rapid hr hs) (add_rapid ht hu),rep_add hr hs,rep_add ht hu,
    inner_add_right,inner_add_right,inner_add_right,
    mean_pair continuous_const hf hy,mean_pair coeffX_cont hf hx,mean_pair coeffZ_cont hf hz,
    mean_pair (coeffX_cont.mul coeffZ_cont) hf hzx]
  simp only [one_mul,Pi.mul_apply,mul_assoc]
  have he := square_reduce (component_cont hy (rep f)) (component_cont hz (rep f))
    (component_cont hx (rep f)) (component_cont hzx (rep f))
    (component_z hy _) (component_x hy _) (component_x hz _)
  exact he.trans (congrArg (innerSL ℂ (rep f)) (translate_zero y))

theorem Smooth.recover (hy : Smooth y) : Rep y (reconstruct y) := by
  have he : ∀ w : H, ⟪w,rep (reconstruct y)⟫_ℂ = ⟪w,y⟫_ℂ :=
    induction (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (fun _ => reconstruct_test hy)
  have h : rep (reconstruct y) = y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right,he,sub_self]
  nth_rw 1 [← h]
  exact read (mem (reconstructed hy))

theorem smooth_iff : Smooth y ↔ ∃ f, rapidWave f ∧ Rep y f := by
  refine ⟨fun hy => ⟨_,reconstructed hy,hy.recover⟩,?_⟩
  rintro ⟨f,hf,he⟩
  rw [he.val]
  exact (smooth_action hf).contDiffAt


end Corner.Orbit
