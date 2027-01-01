module
public import Resonant.Optic.Main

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

def partialCount (P : SurfaceSpec.Expansion s) (f : Field N) (h : ℝ) :=
  (2*π*h)^(N-1) * ∑ i ∈ cut P h, normSq B ρ (f * mode P i)

lemma Window.trace (W : Window Q f) (P : SurfaceSpec.Expansion s) :
    ∃ C > 0, ∀ h > 0, Integrable ((W.bundle s).trace P h) ∧
      |(∫ p, (W.bundle s).trace P h p) - partialCount P f h| ≤ C*h*partialCount P f h := by
  obtain ⟨C,hC,hf⟩ := W.frame P
  refine ⟨C,hC,fun h hh => ?_⟩
  have hi (i : ℕ) (_ : i ∈ cut P h) := (hf h hh i).1
  unfold BandLeak.Bundle.trace partialCount
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (hf _ hh i).2)

lemma absorb {x y z K : ℝ} (hc : 0 ≤ C*h) (hu : C*h ≤ 1/2)
    (hx : |y-x| ≤ C*h*x) (hy : |y-z| ≤ K*h) :
    |x-z| ≤ 2*(K+C*|z|)*h := by
  have ht : |x-z| ≤ C*h*x+K*h := by
    rw [abs_sub_comm] at hx
    exact (abs_sub_le x y z).trans (add_le_add hx hy)
  have hb : x ≤ |x-z| + |z| := by linarith [le_abs_self (x-z),le_abs_self z]
  linarith only [ht,mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_right hu (abs_nonneg (x-z))]

theorem Window.count (W : Window Q f) (P : SurfaceSpec.Expansion s) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), |partialCount P f h - target B ρ f| ≤ C*h := by
  obtain ⟨C,hC,hf⟩ := W.trace P
  have hn := B.hd.1
  obtain ⟨K,hK,hb⟩ := (W.bundle s).integrated P (by omega)
  obtain ⟨hm,he⟩ := W.main s
  refine ⟨2*(K+C*|target B ρ f|),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show 0 < min 1 ((1/2)/C) by positivity))] with h hh hu
  change 0 < h at hh
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (show h ≤ min 1 ((1/2)/C) from hu)
  obtain ⟨hi,hx⟩ := hf _ hh
  have hy := hb _ ⟨hh,h₁⟩ hi hm
  rw [he] at hy
  exact absorb (by positivity) (by rw [mul_comm]; exact (le_div_iff₀ hC).mp h₂) hx hy

end Corner.Optic
