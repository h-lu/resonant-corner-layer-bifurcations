module
public import Resonant.Optic.Inverse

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

def coord (U : E N →L[ℝ] E (N-1)) (x₀ y : E N) := U (y-x₀)

lemma coord_reg (U : E N →L[ℝ] E (N-1)) (x₀ : E N) :
    ContDiff ℝ ∞ (coord U x₀) := U.contDiff.comp (contDiff_id.sub contDiff_const)

lemma coord_deriv (U : E N →L[ℝ] E (N-1)) (x₀ y : E N) :
    HasFDerivAt (coord U x₀) U y :=
  U.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀)

structure Base (B : Sheet N) (ρ : Field N) (x₀ : E N) where
  R : Model (N-1) ≃ₗᵢ[ℝ] E N
  U : E N →L[ℝ] E (N-1)
  Φ : E (N-1) → E N
  center : x₀ ∈ B.D
  axis_eq : R (axis (N-1)) = B.d.normal x₀
  linear : U = Real.sqrt (ρ x₀) • horizontalMap R
  zero : Φ 0 = x₀
  near : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Φ p ∧ Φ p ∈ B.D ∧ coord U x₀ (Φ p) = p
  covers : ∀ᶠ x in 𝓝 x₀, x ∈ B.D → Φ (coord U x₀ x) = x

lemma base (s : DataSet B 1 0 ρ) (hy : y ∈ B.D) : Nonempty (Base B ρ y) := by
  have hp := B.label.1 hy
  obtain ⟨T⟩ := Outside.collar B.hd
  obtain ⟨R,he⟩ := Physical.align (identify B.hd.nontrivialDim) (normal_norm B.hd hp)
  obtain ⟨Q,G,hQ,hG,h₁,h₂,hi,hj⟩ := inverse_chart B.hd hp T he
  let c := Real.sqrt (ρ y)
  have hc : 0 < c := Real.sqrt_pos.mpr (s.weight _ hy)
  let U := c • horizontalMap R
  let V (p : E (N-1)) := includeH (N-1) (c⁻¹ • p)
  have hv : ContDiff ℝ ∞ V := by unfold V; fun_prop
  have hz : V 0 = 0 := by simp [V]
  let Φ := G ∘ V
  have ha : Φ 0 = y := by simp [Φ,hz,hG]
  have ht : Tendsto V (𝓝 0) (𝓝 0) := by simpa only [hz] using hv.continuous.tendsto 0
  have hb : Tendsto Φ (𝓝 0) (𝓝 y) := by
    simpa only [hG] using hj.self_of_nhds.2.continuousAt.tendsto.comp ht
  refine ⟨⟨R,U,Φ,hy,he,rfl,ha,?_,?_⟩⟩
  · filter_upwards [ht.eventually hj,hb.eventually (T.near B.hd hp),
      hb.eventually (Zoom.same_component B.hd hp)] with p h₃ h₄ h₅
    have hx : Q (Φ p) = V p := h₃.1
    have hs : Φ p ∈ B.d.surface := (coord_zero B.hd (T := T) h₄).mp (by rw [← h₁,hx]; rfl)
    refine ⟨h₃.2.comp p hv.contDiffAt,B.label.2 _ hy (h₅ hs),?_⟩
    change c • horizontalMap R (Φ p-y) = p
    rw [← h₂,hx]
    exact smul_inv_smul₀ hc.ne' p
  filter_upwards [hi] with x hx hx'
  have hl : V (coord U y x) = Q x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact ((h₁ x).trans (T.base B.hd (B.label.1 hx')).1).symm
    change c⁻¹ • (c • horizontalMap R (x-y)) = (Q x).snd
    rw [inv_smul_smul₀ hc.ne',h₂]
  rw [show Φ (coord U y x) = G (V _) from rfl,hl,hx]

end Corner.Optic
