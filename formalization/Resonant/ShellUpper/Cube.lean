module
public import Resonant.ShellUpper.Dichotomy
public import Resonant.PulsePool.Result

@[expose] public noncomputable section
namespace Corner.ShellUpper
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Outside MeanZoom
variable {S : Set (Field N)} {D : Set (E N)} {Λ : Refs N} {u w f g : Field N}
  {B C m θ ε : ℝ} {M : ℕ}

open Annulus PulseMatch
variable {p₀ : Pulses N}

def Uniform (d : Data N) (p : Pulses N) (M : ℕ) (B : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e ∈ dataSet p d, Classified e B M 0 h

def OnScales (d : Data N) (p : Pulses N) (M : ℕ) (B : ℝ) :=
  ∀ i, p.H i ≤ 1 ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ e ∈ dataSet p d,
    Classified e B M 0 (timeH (p.H i) t)

theorem uniform (hv : Calibrated v) (hd : Geometry d) (ht : IsPreconnected d.surface)
    (h₁ : Terms p₀) (hb : PulseRefs.Bounds v d p₀) (hm : 2 ≤ M) :
    ∀ᶠ B in atTop, Uniform d p₀ M B := by
  obtain ⟨Λ,A,χ,χb,b,hb⟩ := hb
  rw [PulseRefs.data_eq] at hb
  have hc : Collection v d (PulseRefs.pool p₀ d) Λ :=
    ⟨hd,PulseRefs.bounded hd h₁,_,_,_,_,_,hb⟩
  filter_upwards [classify hc hv ht (show Orders M 0 from ⟨hm,le_rfl,zero_lt_one⟩)] with b h
  filter_upwards [h] with t he e ha
  exact he e (PulseRefs.data_eq d p₀ ▸ subset_wide p₀ d ha)

lemma scales (hh : Down p₀.H) (hu : Uniform d p₀ M B) :
    ∀ᶠ n in atTop, OnScales d (Tail.cut p₀ n) M B := by
  obtain ⟨ε,he,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  have h := hh.2.2.eventually (Iio_mem_nhds (div_pos he (Real.exp_pos 1)))
  filter_upwards [h,hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with n hn h₁ i
  have hl : (Tail.cut p₀ n).H i ≤ p₀.H n := hh.2.1 (show n ≤ Tail.index n i by
    unfold Tail.index; omega)
  refine ⟨hl.trans h₁,fun t ht e hae => ?_⟩
  have hp : 0 < (Tail.cut p₀ n).H i := hh.1 _
  have hx : timeH ((Tail.cut p₀ n).H i) t ∈ Ioo 0 ε :=
    ⟨mul_pos hp (Real.exp_pos _),(mul_le_mul hl
      (Real.exp_le_exp.mpr (abs_le.mp ht).2) (Real.exp_pos _).le (hh.1 n).le).trans_lt
        ((lt_div_iff₀ (Real.exp_pos _)).mp hn)⟩
  exact hq hx e (Tail.data_subset p₀ d n hae)

lemma uniform_cut (hu : Uniform d p₀ M B) (n : ℕ) : Uniform d (Tail.cut p₀ n) M B :=
  hu.mono fun _ he e hae => he e (Tail.data_subset p₀ d n hae)

end Corner.ShellUpper
