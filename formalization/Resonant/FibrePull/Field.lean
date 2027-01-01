module
public import Resonant.FibrePull.Compose

@[expose] public noncomputable section
namespace Corner.FibrePull
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming)
open FibreBase Mixed
open Rotation (ray section_eq)
open FibreGauge (gain gain_smooth)
variable {d : Data N} {d' : Data m} {Φ : E m → E N}
  {T : ι → Field (k+1+j)} {Z₀ : ι → Field (k+1)}
  {A : Base (k+1)} {b₀ : Bool}
variable {ha : Geometry (rotated δ j r)} {Y₀ : Field (k+1+j)}
  {b₁ : Field (k+1)} {a₁ : E (k+1)} {x₁ : E (k+1+j)}

def down (k j : ℕ) (u : Field (k+1+j)) : Field (k+1) :=
  fun a => (gain j a)⁻¹ * u (ray (Rotation.pole j) a)

lemma smooth (hp : HalfSpace δ) (hu : Smooth (rotated δ j r).closed Y₀) :
    Smooth δ.closed (down k j Y₀) := by
  intro a hx
  exact ((gain_smooth j (hp a hx)).inv (FibreGauge.pos j (hp a hx)).ne').mul
    ((hu _ (enters hp hx j r)).comp a (ray (Rotation.pole j)).contDiff.contDiffAt)

lemma recover (hp : HalfSpace δ) (hu : Rotary.Fixed δ j r Y₀)
    (hx : x₁ ∈ (rotated δ j r).closed) :
    FibreGauge.embed j (down k j Y₀) x₁ = Y₀ x₁ := by
  have hm : quotient (k+1) j x₁ ∈ δ.closed := by rwa [Rotation.closed hp] at hx
  have ht := hp _ hm
  have hs := section_eq (Rotation.pole_norm j) ht.le
  simp only [FibreGauge.embed,Function.comp_apply,down]
  rw [mul_inv_cancel_left₀ (FibreGauge.pos j ht).ne']
  exact hu _ (enters hp hm _ _) _ hx hs

lemma lap_eq (he : f =ᶠ[𝓝 x] g) : Lap f x = Lap g x := by
  simp only [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ),(he.iteratedFDeriv ℝ 2).eq_of_nhds]

lemma eigen (ha : Geometry (rotated δ j r)) (hp : HalfSpace δ) (hh : 0 < h)
    (hf : Rotary.Fixed δ j r Y₀) (hs : Smooth (rotated δ j r).closed Y₀)
    (hm : WMode (rotated δ j r) (sectionRef k j Y) (b₁ ∘ quotient (k+1) j) c h b Y₀)
    (hx : a₁ ∈ δ.Ω) :
    Tphys δ (FibreGauge.corrected j (sectionValue k j Y)) b₁ h (down k j Y₀) a₁ =
      b * down k j Y₀ a₁ := by
  let z := ray (Rotation.pole j) a₁
  have ht := hp a₁ (subset_closure hx)
  have hv : quotient (k+1) j z = a₁ := section_eq (Rotation.pole_norm j) ht.le
  have hz : z ∈ (rotated δ j r).Ω := show quotient (k+1) j z ∈ δ.Ω by rwa [hv]
  have he : FibreGauge.embed j (down k j Y₀) =ᶠ[𝓝 z] Y₀ :=
    (ha.isOpen.eventually_mem hz).mono fun _ h => recover hp hf (subset_closure h)
  have hp' : 0 < tau (quotient (k+1) j z) := by rwa [hv]
  have hu : ContDiffAt ℝ 2 (down k j Y₀) (quotient (k+1) j z) := by
    rw [hv]
    exact (smooth hp hs _ (subset_closure hx)).of_le (by simp)
  have hl := FibreGauge.linear (d := δ) (r := r) (V := sectionValue k j Y)
    (β := b₁) hh.ne' hp' hu
  have he' : Tphys (rotated δ j r) (sectionRef k j Y) (b₁ ∘ quotient (k+1) j) h
      (FibreGauge.embed j (down k j Y₀)) z = b * FibreGauge.embed j (down k j Y₀) z := by
    have hm' := hm.2.2 z hz
    unfold Tphys P Lin at hm' ⊢
    rw [lap_eq he,he.eq_of_nhds]
    exact hm'
  erw [he'] at hl
  exact mul_left_cancel₀ (FibreGauge.pos j ht).ne' (by
    simpa only [FibreGauge.embed,Function.comp_apply,hv,mul_left_comm b] using hl.symm)

end Corner.FibrePull
