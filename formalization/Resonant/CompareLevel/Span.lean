module
public import Resonant.CompareLevel.Forms

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}
variable {s : SurfaceSpec.DataSet B (h^2) V 1} {t : Setup B.d U h 1 1}
  (H : Ready P v τ B.D U W χ h) (hm : SurfaceSpec.Matches s v W h)

variable (A : Physical.Expansion t) (S : SurfaceSpec.Expansion s)

lemma in_physical (i : ℕ) : ∃ f, Test B (A.vec i) f := by
  obtain ⟨e,he,hr⟩ := A.realize
  exact ⟨e i,(he i).1,by rw [J_val]; exact (hr i).1⟩

lemma from_physical (hv : Calibrated v) (hc : Cut χ B.d.r₀) (i : ℕ) :
    ∃ ξ, Down v B χ h (A.vec i) ξ := by
  obtain ⟨f,hf⟩ := in_physical A i
  obtain ⟨ξ,hξ⟩ := B.read (TangentCost.amplitude_c2 hv B.hd B.label hc t.pos hf.1)
  exact ⟨ξ,f,hf,hξ.2.1⟩

lemma from_surface (hv : Calibrated v) (τ : Collar B.d) (hc : Cut χ B.d.r₀) (i : ℕ) :
    ∃ u, Lift v B τ χ h (S.vec i) u := by
  obtain ⟨f,hf,_⟩ := SurfacePDE.regularity (S.eig i)
  obtain ⟨u,hu⟩ := test B (TangentCost.classical hv B.hd τ B.label hc hf.1 h)
  exact ⟨u,f,hf,hu⟩

lemma physical_span (k : ℕ) (u : Space B.hd)
    (hu : u ∈ Submodule.span ℝ (range fun i : Fin (k+1) => A.vec i)) :
    t.Q u u ≤ A.val k * ‖t.K u‖^2 := by
  refine TauCeti.apply_self_le_mul_norm_sq_of_mem_span (B := t.Q.toLinearMap₁₂)
    (J := t.K.toLinearMap) A.mono A.ortho ?_ hu
  intro j w
  have he := A.eig j w
  rw [Pi.one_apply,one_mul] at he
  exact he

lemma surface_span (k : ℕ) (ξ : B.space)
    (hξ : ξ ∈ Submodule.span ℝ (range fun i : Fin (k+1) => S.vec i)) :
    s.Q ξ ξ ≤ S.val k * ‖s.K ξ‖^2 :=
  TauCeti.apply_self_le_mul_norm_sq_of_mem_span (B := s.Q.toLinearMap₁₂)
    (J := s.K.toLinearMap) S.mono S.ortho S.eig hξ

include H hm
lemma floor (k : ℕ) : -P.A ≤ S.val k := by
  obtain ⟨f,hf,_⟩ := SurfacePDE.regularity (S.eig k)
  have hg := surface_eq hm hf (-P.A)
  rw [S.eig k,real_inner_self_eq_norm_sq,S.ortho.1 k,one_pow,mul_one,mul_one] at hg
  have hn : 0 ≤ TubeCost.energy v B.d B.D W h (-P.A) f := by
    apply setIntegral_nonneg B.measurable
    intro y hy
    have hl := (abs_le.mp (H.bounded _ hy)).1
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))
  exact sub_nonneg.mp (hg ▸ hn)

end Corner.CompareLevel
