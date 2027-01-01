module
public import Resonant.BandLeak.Data

@[expose] public noncomputable section
namespace Corner.BandLeak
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
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
open PacketTrace (coeff normSq mode)
open PacketBand (test osc principal Amp Phase Regular Divide packet Separates)
variable {J : Set (E N)} {K : Set (E m)} {ξ₀ η₀ : E m}
  {amp S : E m × E N → ℝ} {den : PacketBand.Args (E m) N → ℝ}
variable {L : Bundle B ρ m}

lemma total_bound {c : ℕ → ℝ} (hc : HasSum c M) (hn : ∀ i, 0 ≤ c i)
    (I : Finset ℕ) (hl : ∀ J : Finset ℕ, (∀ i ∈ J, i ∉ I) → ∑ i ∈ J, c i ≤ C) :
    |(∑ i ∈ I, c i) - M| ≤ C := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    ((hc.summable.sum_le_tsum I (fun i _ => hn _)).trans_eq hc.tsum_eq)),sub_le_iff_le_add]
  apply le_of_tendsto hc
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [← Finset.sum_sdiff hJ]
  exact add_le_add_left (hl _ fun i hi => (Finset.mem_sdiff.mp hi).2) _

namespace Bundle
variable (L : Bundle B ρ m) (A : SurfaceSpec.Expansion s)

def intensity (h : ℝ) (p : E m) (i : ℕ) :=
  (coeff A i (L.wave p h 0))^2 + (coeff A i (L.wave p h (-(π/2))))^2

def mass (p : E m) := normSq B ρ (fun y => L.a (p,y))
def trace (h : ℝ) (p : E m) := ∑ i ∈ cut A h, L.intensity A h p i
def main (p : E m) := (closedBall 0 1).indicator L.mass p

lemma parseval (p : E m) (h : ℝ) : HasSum (L.intensity A h p) (L.mass p) := by
  have he := (PacketTrace.parseval A (L.wave_smooth p h 0)).add
    (PacketTrace.parseval A (L.wave_smooth p h (-(π/2))))
  suffices normSq B ρ (L.wave p h 0) + normSq B ρ (L.wave p h (-(π/2))) = L.mass p from
    this ▸ he
  have hi (θ) : IntegrableOn (fun y => ρ y * L.wave p h θ y ^ 2) B.D (area N) := Surface.integral B.hd B.label
    (s.hw.mul ((Surface.c2 (L.wave_smooth p h θ)).cont.pow 2))
  rw [normSq,normSq,← integral_add (hi _) (hi _)]
  refine setIntegral_congr_fun B.measurable fun y _ => ?_
  simp only [wave,PacketBand.test,osc,add_zero,← sub_eq_add_neg,Real.cos_sub_pi_div_two,mul_pow]
  linear_combination ρ y * L.a (p,y)^2 * Real.sin_sq_add_cos_sq (L.phase (p,y)/h)

def Forbidden (h : ℝ) (p : E m) (i : ℕ) :=
  if ‖p‖ ≤ 1 then i ∉ cut A h else i ∈ cut A h

lemma deviation (p : E m) (h : ℝ)
    (hu : ∀ I : Finset ℕ, (∀ i ∈ I, Forbidden A h p i) →
      ∑ i ∈ I, L.intensity A h p i ≤ C) :
    |L.trace A h p - L.main p| ≤ C := by
  by_cases hp : ‖p‖ ≤ 1
  · rw [main,indicator_of_mem (by simpa)]
    exact total_bound (L.parseval A p h) (fun i => by unfold intensity; positivity)
      (cut A h) (fun I hI => hu I (by simpa [Forbidden,hp]))
  have hn : 0 ≤ L.trace A h p := by unfold trace intensity; positivity
  rw [main,indicator_of_notMem (by simpa using hp),sub_zero,abs_of_nonneg hn]
  exact hu _ (by simp [Forbidden,hp])

end Bundle

end Corner.BandLeak
