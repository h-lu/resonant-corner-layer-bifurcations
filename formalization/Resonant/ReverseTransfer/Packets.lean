module
public import Resonant.PacketGap.Source

@[expose] public noncomputable section
namespace Corner.ReverseTransfer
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer
variable {l₀ : ι → Fin m → ℝ} {f₀ : ι → Fin m → Field N}
    {w₀ y₀ : ι → Fin m → Packet r₀} {ℓ : ι → ℝ}

/-- Ordered orthonormal physical modes. Their multiplicity is fixed, and this
condition does not require them to exhaust their spectral subspace. -/
def Modes (β : Weight B) (U : Family N) (h : ℝ) (I : Set ℝ)
    (l : Fin m → ℝ) (f : Fin m → Field N) :=
  (∀ j, l j ∈ I ∧ WMode B.d U β.field (density N) h (l j) (f j)) ∧
  ∀ j q, j ≠ q → weighted B.d β.field (density N) h (f j) (f q) = 0

structure Tests (R : Regime ι) (v : Normal) (M : Fin r₀ → Cylinder)
    (l : ι → Fin m → ℝ) (w y : ι → Fin m → Packet r₀) : Prop where
  fields : ∀ᶠ i in R.l, ∀ j, RealPacket M (w i j) ∧ RealPacket M (y i j) ∧
    PacketGap.Residual v M (R.h i) (l i j) (w i j) (y i j)
  mass : ∀ j q, Approx R (fun i => packetPair (w i j) (w i q)) (fun _ => if j = q then 1 else 0)
  error : ∀ j, Cost R true (fun i => packetPair (y i j) (y i j))

structure Pullback (β : Weight B) (U : Family N) (v : Normal) (M : Fin r₀ → Cylinder)
    (S : ℝ) : Prop where
  calibrated : Calibrated v
  models : ∀ i, ModelSmooth (M i)
  pos : 0 < S
  transport : ∀ {ι : Type} {R : Regime ι} {m : ℕ} {l : ι → Fin m → ℝ}
    {f : ι → Fin m → Field N},
    (∀ᶠ i in R.l, Modes β U (R.h i) (Icc (-(2*S)) (2*S)) (l i) (f i)) →
    ∃ w y, Tests R v M l w y

lemma small_half (hd : Cost R true δ) : ∀ᶠ i in R.l, |δ i| < 1/2 := by
  filter_upwards [hd 1,R.zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with i hi hh
  simpa only [Real.norm_eq_abs,Real.rpow_one] using
    (show ‖δ i‖ < 1/2 from hi.trans_lt (by rw [Real.rpow_one]; exact hh))

lemma Tests.unit (ht : Tests R ν₀ 𝓜 l₀ w₀ y₀) (j : Fin m) :
    ∀ᶠ i in R.l, 1/2 < packetPair (w₀ i j) (w₀ i j) := by
  filter_upwards [small_half (ht.mass j j).diff] with i hi
  simp only [ite_true,abs_lt] at hi
  linarith

lemma near_threshold (hd : Cost R true δ) (L : ℝ) :
    ∀ᶠ i in R.l, δ i < (R.h i ^ L)^2 * (1/2) := by
  have hc := small_half ((hd.mul (RankOne.inv_power R L)).mul (RankOne.inv_power R L))
  filter_upwards [hc,R.pos] with i hi hp
  have he := (le_abs_self _).trans_lt hi
  have hh := Real.rpow_pos_of_pos hp L
  change δ i * (R.h i ^ L)⁻¹ * (R.h i ^ L)⁻¹ < 1/2 at he
  field_simp at he
  linarith

lemma Tests.close (ht : Tests R ν₀ 𝓜 l₀ w₀ y₀)
    (hs : ∀ᶠ i in R.l, Nonempty (Packets.System ν₀ 𝓜 (R.h i))) (L : ℝ) (j : Fin m) :
    ∀ᶠ i in R.l, ∃ a u, MMode ν₀ 𝓜 (R.h i) a u ∧ |a-l₀ i j| < R.h i ^ L := by
  filter_upwards [ht.fields,ht.unit j,near_threshold (ht.error j) L,hs,R.pos]
    with i hi hu he ⟨P⟩ hp
  exact PacketGap.near P (hi j).1 (hi j).2.1 (hi j).2.2 (Real.rpow_pos_of_pos hp L)
    (he.trans_le (mul_le_mul_of_nonneg_left hu.le (sq_nonneg _)))

end Corner.ReverseTransfer
