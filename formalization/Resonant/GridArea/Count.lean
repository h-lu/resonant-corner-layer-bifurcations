module
public import Resonant.GridArea.Volume

@[expose] public noncomputable section
namespace Corner.GridArea
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}
open GridSign (Shell point)
open Metric
open scoped Real ENNReal
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
  {f : ℝ → ℝ} {i₀ j₀ : ℤ} {w : ℤ × ℤ}

lemma eventual_bounds (T : Tile M X f) (hf : ∀ r ≥ 0, 0 ≤ f r)
    (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      f (Real.sqrt v.a/h-D) ≤ (neg M L h).ncard * M.ρ ∧
      (neg M L h).ncard * M.ρ ≤ f (Real.sqrt v.a/h+D) := by
  obtain ⟨K,hK,hg⟩ := GridSign.shell hv hm hw
  have hρ := hm.1
  refine ⟨K+(M.ρ+1),by positivity,?_⟩
  filter_upwards [hg,GridSign.tiny (K+(M.ρ+1)) (Real.sqrt_pos.mpr hv.a_pos)] with h hh hs
  exact T.bounds hh rfl ((le_div_iff₀ hh.spec.pos).mpr hs) hf

def lineMain (v : Normal) (M : Cylinder) (h : ℝ) := 2*Real.sqrt v.a/(h*M.ρ)

lemma linear (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = false) (hw : Waves v M L ψ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      |((grid M L h (Iio 0)).ncard:ℝ) - lineMain v M h| ≤ C := by
  obtain ⟨D,hD,hb⟩ := eventual_bounds (plane hm.1 ht) (by intros; positivity) hv hm hw
  have hρ := hm.1
  refine ⟨2*D/M.ρ,by positivity,?_⟩
  filter_upwards [hb] with h hh
  rw [lineMain,← div_div,abs_le,neg_div']
  change -(2*D)/M.ρ ≤ ((neg M L h).ncard:ℝ) - _ ∧
    ((neg M L h).ncard:ℝ) - _ ≤ _
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hρ,sub_le_iff_le_add,← add_div,
    le_div_iff₀ hρ]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith [hh.1,hh.2]

lemma quadratic (hρ : 0 < ρ) (hh : 0 < h) (hs : h ≤ 1) (hD : 0 < D)
    (h₁ : π*(A/h-D)^2 ≤ x*ρ) (h₂ : x*ρ ≤ π*(A/h+D)^2) :
    |x - π*A^2/(ρ*h^2)| ≤ (π*(2*A*D+D^2)/ρ)/h := by
  apply (mul_le_mul_iff_left₀ hρ).mp
  rw [← show |(x - π*A^2/(ρ*h^2))*ρ| = |x - π*A^2/(ρ*h^2)| * ρ by rw [abs_mul,abs_of_pos hρ],sub_mul,show π*A^2/(ρ*h^2)*ρ = π*(A/h)^2 by field_simp,
    show π*(2*A*D+D^2)/ρ/h*ρ = π*(2*A*D+D^2)/h by field_simp,abs_le]
  have ht := mul_le_mul_of_nonneg_left ((one_le_inv₀ hh).mpr hs)
    (show 0 ≤ π*D^2 by positivity)
  rw [← div_eq_mul_inv,mul_one] at ht
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith [show 0 ≤ π*D^2 by positivity]

lemma planar (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      |((grid M L h (Iio 0)).ncard:ℝ) - π*v.a/(M.ρ*h^2)| ≤ C/h := by
  obtain ⟨D,hD,hb⟩ := eventual_bounds (torus hm.1 ht) (by intros; positivity) hv hm hw
  have hρ := hm.1
  have ha := hv.a_pos
  refine ⟨π*(2*Real.sqrt v.a*D+D^2)/M.ρ,by positivity,?_⟩
  filter_upwards [hb,eventually_mem_nhdsWithin,Azimuth.small.eventually
    (ge_mem_nhds zero_lt_one)] with h hh hp hs
  have he := quadratic hρ hp hs hD hh.1 hh.2
  rwa [Real.sq_sqrt ha.le] at he

end Corner.GridArea
