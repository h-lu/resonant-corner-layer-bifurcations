module
public import Resonant.Optic.Base

@[expose] public noncomputable section
namespace Corner.Optic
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
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)

def lift (U : E N →L[ℝ] E (N-1)) (d : Data N) (y : E N) (p : E (N-1)) : E N :=
  Corner.project d y (U.adjoint p)

lemma lift_pair (U : E N →L[ℝ] E (N-1)) (d : Data N) (y v : E N) (p : E (N-1)) :
    ⟪lift U d y p,v⟫ = ⟪p,U (Corner.project d y v)⟫ := by
  rw [lift,symmetry,ContinuousLinearMap.adjoint_inner_left]

lemma lift_grad (U : E N →L[ℝ] E (N-1)) (d : Data N) (x₀ y : E N) (p : E (N-1))
    {S : RayPath.State (N-1) → ℝ} (hS : ContDiff ℝ ∞ S) :
    grad d (fun z => S (coord U x₀ z,p)) y =
      lift U d y (RayPath.spatial S (coord U x₀ y,p)) := by
  apply ext_inner_right ℝ
  intro v
  have hd := ((hS.differentiable (by simp)) (coord U x₀ y,p)).hasFDerivAt.comp y
    ((coord_deriv U x₀ y).prodMk (hasFDerivAt_const p y))
  rw [Surface.grad,tang_inner,lift_pair,RayPath.spatial_eval]
  change fderiv ℝ (S ∘ fun z => (coord U x₀ z,p)) y _ = _
  rw [hd.fderiv]
  rfl

lemma Base.center_lift (Z : Base B ρ x₀) (p : E (N-1)) :
    lift Z.U B.d x₀ p = Real.sqrt (ρ x₀) • Z.R (includeH (N-1) p) := by
  have ht : Z.U.adjoint p = Real.sqrt (ρ x₀) • Z.R (includeH (N-1) p) := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,Z.linear,smul_apply,
      real_inner_smul_right,real_inner_smul_left,← Z.R.symm.inner_map_map
        (Z.R (includeH (N-1) p)) v,Z.R.symm_apply_apply,WithLp.prod_inner_apply]
    simp [horizontalMap]
  rw [lift,Corner.project,ht,← Z.axis_eq,real_inner_smul_right,Z.R.inner_map_map,
    axis_inner,includeH_fst,mul_zero,zero_smul,sub_zero]

def Base.freq (Z : Base B ρ x₀) (q : RayPath.State (N-1)) :=
  ‖lift Z.U B.d (Z.Φ q.1) q.2‖^2 / ρ (Z.Φ q.1)

lemma Base.symbol (Z : Base B ρ x₀) (s : DataSet B 1 0 ρ) :
    ∃ A : RayPath.Symbol (N-1), ∀ᶠ ξ in 𝓝 0, ∀ p, A.H (ξ,p) = Z.freq (ξ,p) := by
  obtain ⟨n,hn,_,h₁⟩ := WavePhase.extend (f := B.d.normal ∘ Z.Φ)
    (isCompact_singleton (x := (0 : E (N-1)))) (by
      rintro _ rfl
      filter_upwards [Z.near] with ξ h
      exact (Surface.normal_smooth B.hd (B.label.1 h.2.1)).comp ξ h.1)
  obtain ⟨r,hr,_,h₂⟩ := WavePhase.extend (f := fun ξ => (ρ (Z.Φ ξ))⁻¹)
    (isCompact_singleton (x := (0 : E (N-1)))) (by
      rintro _ rfl
      filter_upwards [Z.near] with ξ h
      exact ((s.reg _ h.2.1).comp ξ h.1).inv (s.weight _ h.2.1).ne')
  let H (q : RayPath.State (N-1)) := ‖Z.U.adjoint q.2 -
    ⟪n q.1,Z.U.adjoint q.2⟫ • n q.1‖^2 * r q.1
  have hm : ∀ᶠ ξ in 𝓝 0, ∀ p, H (ξ,p) = Z.freq (ξ,p) := by
    filter_upwards [h₁ _ rfl,h₂ _ rfl] with ξ hx hy
    intro p
    simp only [H,freq,lift,Corner.project,hx,hy,Function.comp_apply,div_eq_mul_inv]
  refine ⟨⟨H,?_,?_,?_⟩,hm⟩
  · unfold H
    simp only [← real_inner_self_eq_norm_sq]
    have hu : ContDiff ℝ ∞ (fun q : RayPath.State (N-1) => Z.U.adjoint q.2) :=
      Z.U.adjoint.contDiff.comp contDiff_snd
    have hv : ContDiff ℝ ∞ (fun q : RayPath.State (N-1) => n q.1) := hn.comp contDiff_fst
    have hw := hu.sub ((hv.inner ℝ hu).smul hv)
    exact (hw.inner ℝ hw).mul (hr.comp contDiff_fst)
  · intro p
    rw [hm.self_of_nhds p]
    simp only [freq,Z.zero,Z.center_lift,norm_smul,Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map,mul_pow,sq_abs,Real.sq_sqrt (s.weight _ Z.center).le,
      mul_div_cancel_left₀ _ (s.weight _ Z.center).ne']
    rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
    simp
  intro ξ p a
  simp only [H,map_smul,real_inner_smul_right,← smul_eq_mul (a := a),smul_assoc,
    ← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]

end Corner.Optic
