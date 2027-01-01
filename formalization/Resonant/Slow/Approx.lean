module
public import Resonant.Slow.Potential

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
variable {B Z₁ : Coeff N}

def error (T : Collar d) (Y B : Coeff N) (n : ℕ) (h : ℝ) (g : Field N) :=
  operate g h (innerSum T.ρ Y n h) - innerSum T.ρ B n h

lemma change (T : Collar d) (Y B : Coeff N) (n : ℕ) (h : ℝ) (f g : Field N) (x : E N) :
    error T Y B n h f x =
      error T Y B n h g x + (f x-g x)*innerSum T.ρ Y n h x := by
  simp only [error,operate,Pi.sub_apply]
  ring

lemma error_off (q : Patch d D T K) (hb : SeriesBound T K B) (hy : SeriesBound T K Y)
    (hx : x ∉ K) (n : ℕ) (h : ℝ) (g : Field N) : error T Y B n h g x = 0 := by
  have hz := hy.off q hx n h
  rw [error,Pi.sub_apply,(hb.off q hx n h).eq_of_nhds,operate,UC.lap_congr hz,hz.eq_of_nhds]
  simp [Lap,show (0:Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]

lemma Formal.canonical (hy : Formal T K W B Y) (q : Patch d D T K)
    (hw : RefBuild.Tube v d D T W) (hv : Preliminary d T W V)
    (hb : SeriesBound T K B) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), SupLE d (error T Y B n h (Z d V h)) (C*h^(n+1)) := by
  obtain ⟨c,hc,hs⟩ := series_potential hv n
  obtain ⟨b,hb',ht⟩ := hy.rapid.remainder_bound q hw n
  obtain ⟨a,ha,h₁⟩ := hy.rapid.uniform q n
  refine ⟨b+c*a,by positivity,?_⟩
  filter_upwards [hs,small] with h hs hh x _
  have hp := hh.1
  have hi : h ∈ Ioc (0:ℝ) 1 := ⟨hp,hh.2.le⟩
  by_cases hx : x ∈ K
  · have ht' : |remainder T W Y n h x| ≤ b := by simpa using ht _ hi x trivial
    have h₁' : |innerSum T.ρ Y n h x| ≤ a := by simpa using h₁ _ hi x trivial
    have he : error T Y B n h ((2:ℝ) • innerSum T.ρ W n h) x =
        h^(n+1)*remainder T W Y n h x := formula q.geo hy (q.sub hx) n hp
    rw [change T Y B n h _ ((2:ℝ) • innerSum T.ρ W n h),he,Pi.smul_apply,smul_eq_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hp _)]
    exact (add_le_add (mul_le_mul_of_nonneg_left ht' (by positivity))
      (mul_le_mul (hs _ (q.band hx)) h₁' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  rw [error_off q hb hy.rapid hx,abs_zero]
  positivity

lemma SeriesBound.change_bound (hy : SeriesBound T K Y) (q : Patch d D T K)
    (hc : 0 < C) (n : ℕ) :
    ∃ b > 0, ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g, ClosePotential d D n C h f g →
      ∀ x ∈ d.closed, |(f x-g x)*innerSum T.ρ Y n h x| ≤ b*h^(n+1) := by
  obtain ⟨a,ha,hu⟩ := hy.uniform q n
  obtain ⟨b,hb,ht⟩ := hy.tail q n (n+2)
  refine ⟨C*max a b,by positivity,fun h hh f g he x hx => ?_⟩
  have hp := hh.1
  rw [abs_mul]
  by_cases hm : x ∈ Locality.coreTube d D h
  · have h₁ : |innerSum T.ρ Y n h x| ≤ a := by simpa using hu _ hh x trivial
    exact (mul_le_mul (he.2 x hx hm) (h₁.trans (le_max_left a b)) (abs_nonneg _) (by positivity))
      |>.trans_eq (by ring)
  have ht' := (ht _ hh x hm).trans
    (mul_le_mul_of_nonneg_right (le_max_right a b) (pow_nonneg hp.le _))
  refine (mul_le_mul (he.1 x hx) ht' (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ _ (n+1)]
  field_simp

theorem Formal.approx (hy : Formal T K W B Y) (q : Patch d D T K)
    (hw : RefBuild.Tube v d D T W) (hv : Preliminary d T W V)
    (hb : SeriesBound T K B) (hc : 0 < C) (n : ℕ) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g, ClosePotential d D n C h g (Z d V h) →
      SupLE d (error T Y B n h g) (b*h^(n+1)) := by
  obtain ⟨a,ha,h₁⟩ := hy.canonical q hw hv hb n
  obtain ⟨b,hb',h₂⟩ := hy.rapid.change_bound q hc n
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [small,h₁] with h hh h₁ g he x hx
  rw [change T Y B n h g (Z d V h),add_mul]
  exact (abs_add_le ..).trans (add_le_add (h₁ x hx) (h₂ h ⟨hh.1,hh.2.le⟩ _ _ he x hx))


end Corner.Slow
