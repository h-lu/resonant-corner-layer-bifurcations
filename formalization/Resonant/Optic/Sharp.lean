module
public import Resonant.Optic.Partition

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
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}
open RayPath (spatial Symbol)
open WavePhase (Phase)
variable {A : Symbol n} {F : Phase A} {z₀ p₁ : E n}
open PacketTrace (mode normSq coeff)
open PacketBand (principal)
open Real (cos sin)
open scoped Real
variable {Q : Chart B ρ x₀}
variable {W : Window Q f}
open BandLeak (cut)
variable {P : SurfaceSpec.Expansion s}

namespace Partition
variable {I : Finset B.D} {w₀ : B.D → Field N} (H : Partition B ρ I w₀)
include H

lemma cont (i : B.D) : ContinuousOn (w₀ i) B.D := by
  obtain ⟨_,h⟩ := H.localize i
  exact (Surface.c2 h.reg).cont

lemma sum_norm (P : SurfaceSpec.Expansion s) (j : ℕ) :
    ∑ i ∈ I, normSq B ρ (w₀ i * mode P j) = 1 := by
  have hi (i : B.D) (_ : i ∈ I) :
      Integrable (fun y => ρ y * ((w₀ i * mode P j) y)^2) ((area N).restrict B.D) :=
    Surface.integral B.hd B.label
      (s.hw.mul (((H.cont i).mul (PacketTrace.cont P j)).pow 2))
  rw [← PacketTrace.unit P j]
  unfold normSq
  rw [← integral_finsetSum I hi]
  apply setIntegral_congr_fun B.measurable
  intro y hy
  simp only [Pi.mul_apply,mul_pow,← Finset.mul_sum,← Finset.sum_mul,H.unity y hy,one_mul]

lemma sum_count (P : SurfaceSpec.Expansion s) (h : ℝ) :
    ∑ i ∈ I, partialCount P (w₀ i) h = (2*π*h)^(N-1) * (WeightRank.count P h:ℝ) := by
  unfold partialCount
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp [H.sum_norm,BandLeak.card_cut]

lemma sum_target (s : DataSet B 1 0 ρ) :
    ∑ i ∈ I, target B ρ (w₀ i) = WeightRank.mass B ρ := by
  have hi (i : B.D) (_ : i ∈ I) :
      Integrable (fun y => w₀ i y^2 * ρ y ^ (((N-1:ℕ):ℝ)/2)) ((area N).restrict B.D) :=
    Surface.integral B.hd B.label
      (((H.cont i).pow 2).mul (s.hw.rpow_const fun y hy => Or.inl (s.weight _ hy).ne'))
  unfold target WeightRank.mass
  rw [← Finset.mul_sum,← integral_finsetSum I hi]
  congr 1
  apply setIntegral_congr_fun B.measurable
  intro y hy
  simp only [← Finset.sum_mul,H.unity y hy,one_mul]

theorem sharp (P : SurfaceSpec.Expansion s) : WeightRank.Sharp P := by
  have hp (i : B.D) : ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      |partialCount P (w₀ i) h - target B ρ (w₀ i)| ≤ C*h := by
    obtain ⟨_,h⟩ := H.localize i
    exact h.count P
  choose C hc he using hp
  refine ⟨(∑ i ∈ I, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => (hc i).le)) one_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all_finite I.finite_toSet).mpr (fun i _ => he i)] with h hh hu
  change 0 < h at hh
  rw [← H.sum_count,← H.sum_target s,← Finset.sum_sub_distrib,add_mul,one_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hu).trans
    (le_add_of_nonneg_right hh.le))

end Partition

theorem sharp (B : Sheet N) {ρ : Field N} {s : DataSet B 1 0 ρ} (P : SurfaceSpec.Expansion s) :
    WeightRank.Sharp P := by
  obtain ⟨I,w,H⟩ := partition s
  exact H.sharp P

end Corner.Optic
