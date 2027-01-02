module
public import Resonant.Slow.Sum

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

def ClosePotential (d : Data N) (D : Set (E N)) (n : ℕ) (C h : ℝ) (f g : Field N) :=
  (∀ x ∈ d.closed, |f x - g x| ≤ C/h) ∧
  ∀ x ∈ d.closed, x ∈ Locality.coreTube d D h → |f x - g x| ≤ C*h^(n+1)

lemma large_scale (hd : Geometry d) (hu : Weights d U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, |Z d U h x| ≤ C/h := by
  obtain ⟨_,_,C,hC,hb⟩ := hu
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn
    (show ContinuousOn d.q d.closed from fun _ hx =>
      (hd.gap_smooth _ hx).continuousAt.continuousWithinAt)
  refine ⟨C*(1+|M|),by positivity,?_⟩
  filter_upwards [hb,small] with h hh ht x hx
  have hp := ht.1
  have he := (le_add_of_nonneg_right (abs_nonneg _)).trans (hh x hx).2
  refine he.trans ?_
  rw [weight]
  have hq : |d.q x| ≤ |M| := by simpa using (hM _ hx).trans (le_abs_self M)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  exact add_le_add ht.2.le hq

lemma compare_reference (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Reference v d D V) :
    ∃ C > 0, ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ClosePotential d D n C h (Z d U h) (Z d V h) := by
  obtain ⟨a,ha,h₁⟩ := large_scale hd hu.2.2.1
  obtain ⟨b,hb,h₂⟩ := large_scale hd hw.2.2.1
  have he : Locality.Linked v d d D U V :=
    ⟨hd,hd,hl,hl,fun _ _ _ => rfl,fun _ _ _ => rfl,hu,hw⟩
  refine ⟨a+b+1,by positivity,fun n => ?_⟩
  filter_upwards [h₁,h₂,he.coreTube hv (n+1),small] with h h₁ h₂ hi ht
  have hp := ht.1
  constructor
  · intro x hx
    refine (abs_sub ..).trans ((add_le_add (h₁ _ hx) (h₂ _ hx)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hp.le
  intro x hx hc
  exact (hi x hc hx hx).1.trans (le_mul_of_one_le_left (by positivity) (by linarith))

lemma series_potential (hv : Preliminary d T W V) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ RefBuild.band d,
      |Z d V h x - 2*innerSum T.ρ W n h x| ≤ C*h^(n+1) := by
  obtain ⟨C,hC,hb⟩ := (hv.inner n).size
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb,small] with h hh ht x hx
  have hp := ht.1
  have he : Z d V h x - 2*innerSum T.ρ W n h x =
      2*(V - inside d T.ρ W n) h x / h := by
    simp only [Z,Pi.sub_apply,inside]
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos hp,abs_of_pos zero_lt_two,div_le_iff₀ hp]
  apply le_trans (mul_le_mul_of_nonneg_left (hh x hx) zero_le_two)
  rw [show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_succ _ (n+1)]
  exact le_of_eq (by ring)


end Corner.Slow
