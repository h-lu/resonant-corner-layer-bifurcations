module
public import Resonant.Slow.Invert

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}

structure Patch (d : Data N) (D : Set (E N)) (T : Collar d) (K : Set (E N)) : Prop where
  geo : Geometry d
  label : Label d D
  compact : IsCompact K
  band : K ⊆ RefBuild.band d
  foot : ∀ x ∈ K, T.π x ∈ D

lemma patch (hd : Geometry d) (hl : Label d D) (T : Collar d) (hb : b < d.r₀) :
    Patch d D T (Locality.strip d D b) := by
  refine ⟨hd,hl,Locality.strip_compact hd hl b,?_,?_⟩
  · rintro _ ⟨y,hy,t,ht,rfl⟩
    exact at_band hd T (hl.1 hy) ((abs_le.mpr ht).trans hb.le)
  rintro _ ⟨y,hy,t,ht,rfl⟩
  have h := T.inverse _ (hl.1 hy) _ ((abs_le.mpr ht).trans_lt (hb.trans T.radius))
  simp only [h.2,hy]

lemma Patch.sub (q : Patch d D T K) : K ⊆ region T := q.band.trans (band_region T)

lemma Patch.domain (q : Patch d D T K) : K ⊆ d.Ω := fun _ hx => (T.local_info _ (q.sub hx)).1

lemma Off.sample (hf : Off K F) (hx : x ∉ K) (g : Field N) (h : ℝ) :
    RefBuild.sample g h F x = 0 := by rw [RefBuild.sample,hf x hx]; rfl

lemma Off.near (hf : Off K F) (hk : IsClosed K) (hx : x ∉ K) (g : Field N) (h : ℝ) :
    RefBuild.sample g h F =ᶠ[𝓝 x] 0 :=
  (hk.isOpen_compl.eventually_mem hx).mono fun _ hy => hf.sample hy _ _

lemma Off.lap (hf : Off K F) (hk : IsClosed K) (hx : x ∉ K) (g : Field N) (h : ℝ) :
    Lap (RefBuild.sample g h F) x = 0 := by
  rw [UC.lap_congr (hf.near hk hx g h)]
  simp [Lap,show (0:Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]

namespace Rapid
variable (hf : Rapid (region T) K F) (q : Patch d D T K)
include hf q

lemma smooth (h : ℝ) : ContDiff ℝ ∞ (sample T.ρ h F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ K
  · exact sample_smooth (coord_smooth T) hf.reg h _ (q.sub hx)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hf.off.near q.compact.isClosed hx _ _)

lemma classical (h : ℝ) : ClassicalField d (sample T.ρ h F) := by
  refine ⟨fun _ _ => (hf.smooth q h).contDiffAt.of_le (by simp),?_⟩
  intro x hx ν _
  have hn : x ∉ K := fun h => hx.2 (by rw [q.geo.isOpen.interior_eq]; exact q.domain h)
  rw [(hf.off.near q.compact.isClosed hn T.ρ h).fderiv_eq]
  simp

lemma lap (x : E N) (h : ℝ) :
    Lap (sample T.ρ h F) x =
      sample T.ρ h (RefBuild.slow F) x + h⁻¹ * sample T.ρ h (RefBuild.mixed T.ρ F) x +
      (h⁻¹)^2 * sample T.ρ h (rd F 2) x := by
  by_cases hx : x ∈ K
  · rw [sample_lap (region_open T) (coord_smooth T) hf.reg (q.sub hx),coord_unit q.geo (q.sub hx),
      mul_one]
  have hk := q.compact.isClosed
  rw [hf.off.lap hk hx,(hf.slow (region_open T) hk).off.sample hx,
    (hf.mixed (region_open T) hk (coord_smooth T)).off.sample hx,(hf.line 2).off.sample hx]
  ring

lemma bound :
    ∃ C > 0, ∀ x s, |F x s| ≤ C := by
  obtain ⟨C,hC,hc⟩ := (hf.decay 0).bound.weight q.sub q.compact
  refine ⟨C,hC,fun x s => ?_⟩
  by_cases hx : x ∈ K
  · simpa using hc x hx s
  simp [hf.off x hx,hC.le]

end Rapid



lemma outside (hh : 0 < h) (hs : Real.sqrt h ≤ |s|) (n : ℕ) :
    (1+|s/h|)^(-(↑(2*n) : ℤ)) ≤ h^n := by
  have he : (1+|s/h|)^2 ≥ h⁻¹ := by
    have ht : h ≤ |s|^2 := (Real.sq_sqrt hh.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2)
    refine le_trans (b := |s/h|^2) ?_ (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left one_pos.le) 2)
    rw [abs_div,abs_of_pos hh,div_pow,le_div_iff₀ (by positivity),sq,inv_mul_cancel_left₀ hh.ne']
    exact ht
  rw [zpow_neg,zpow_natCast,pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ (by positivity) hh).mpr he) _

lemma Rapid.tail (hf : Rapid (region T) K F) (q : Patch d D T K) (n : ℕ) :
    ∃ C > 0, ∀ h > 0, ∀ x ∉ Locality.coreTube d D h, |sample T.ρ h F x| ≤ C*h^n := by
  obtain ⟨C,hC,hc⟩ := (hf.decay (-(↑(2*n) : ℤ))).bound.weight q.sub q.compact
  refine ⟨C,hC,fun h hh x hx => ?_⟩
  by_cases hk : x ∈ K
  · have he : Real.sqrt h ≤ |T.ρ x| := le_of_not_gt fun hs =>
      hx ⟨_,q.foot _ hk,T.ρ x,abs_le.mp hs.le,(T.local_info _ (q.sub hk)).2.2.2.2.1⟩
    exact (hc x hk _).trans (mul_le_mul_of_nonneg_left (outside hh he n) hC.le)
  rw [hf.off.sample hk,abs_zero]
  positivity


end Corner.Slow
