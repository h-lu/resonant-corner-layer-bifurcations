module
public import Resonant.Drift.Series

@[expose] public noncomputable section
namespace Corner.Drift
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
open Slow
variable {V₀ : Family N}

def combined (W Y : Coeff N) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), Y i * speedCoeff W (n-i)

lemma combined_rapid (hw : RefBuild.Tube v d D T W) (hy : SeriesBound T K Y) :
    SeriesBound T K (combined W Y) := by
  refine fun n => Rapid.sum (region_open T) fun i _ => ?_
  rw [mul_comm]
  exact (hy i).mul (growth hw (n-i)) (region_open T)

def upper (T : Collar d) (W Y : Coeff N) (n : ℕ) (h : ℝ) (x : E N) :=
  let s := T.ρ x / h
  high n h (RefBuild.value Y x s) (RefBuild.value (speedCoeff W) x s)

lemma upper_bound (q : Patch d D T K) (hw : RefBuild.Tube v d D T W) (hy : SeriesBound T K Y)
    (n : ℕ) : Uniform (fun _ => univ) 0 (upper T W Y n) := by
  let A : ℕ → ℕ → Family N := fun i j h x =>
    if n < i+j then h^(i+j-(n+1)) *
      (sample T.ρ h (Y i) x * sample T.ρ h (speedCoeff W j) x) else 0
  have ha (i j : ℕ) : Uniform (fun _ => univ) 0 (A i j) := by
    unfold A
    split_ifs
    · have hr := ((hy i).mul (growth hw j) (region_open T)).uniform q
      simpa only [sample,Pi.mul_apply,mul_comm (speedCoeff W j _ _)] using hr.power (i+j-(n+1))
    exact Uniform.zero ..
  exact Uniform.sum (I := Finset.range (n+1))
    (f := fun i h x => ∑ j ∈ Finset.range (n+1), A i j h x)
    (fun i _ => Uniform.sum (f := A i) (fun j _ => ha i j))

lemma combine (T : Collar d) (W Y : Coeff N) (n : ℕ) (h : ℝ) (x : E N) :
    innerSum T.ρ (speedCoeff W) n h x * innerSum T.ρ Y n h x =
      innerSum T.ρ (combined W Y) n h x + h^(n+1)*upper T W Y n h x := by
  rw [mul_comm,innerSum,innerSum,product]
  simp only [innerSum,upper,trunc,Slow.convolution,RefBuild.value,combined,Finset.sum_apply,Pi.mul_apply]

lemma canonical (q : Patch d D T K) (hw : RefBuild.Tube v d D T W)
    (hp : Preliminary d T W V) (hy : SeriesBound T K Y) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      SupLE d (rate d V h * innerSum T.ρ Y n h - innerSum T.ρ (combined W Y) n h)
        (C*h^(n+1)) := by
  obtain ⟨a,ha,he⟩ := series hw hp n
  obtain ⟨b,hb,hu⟩ := hy.uniform q n
  obtain ⟨c,hc,ht⟩ := upper_bound q hw hy n
  refine ⟨a*b+c,by positivity,?_⟩
  filter_upwards [small,he] with h hh hi x _
  have h₀ := hh.1
  have hl : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,hh.2.le⟩
  rw [Pi.sub_apply,Pi.mul_apply]
  by_cases hx : x ∈ K
  · have hu' : |innerSum T.ρ Y n h x| ≤ b := by simpa using hu _ hl x trivial
    have ht' : |upper T W Y n h x| ≤ c := by simpa using ht _ hl x trivial
    rw [← sub_add_cancel (rate d V h x) (innerSum T.ρ (speedCoeff W) n h x),
      add_mul,combine,add_comm (innerSum T.ρ (combined W Y) n h x),← add_assoc,add_sub_cancel_right]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos h₀ _)]
    exact (add_le_add (mul_le_mul (hi x (q.band hx)) hu' (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left ht' (by positivity))).trans_eq (by ring)
  rw [(hy.off q hx n h).eq_of_nhds,((combined_rapid hw hy).off q hx n h).eq_of_nhds]
  simp only [Pi.zero_apply,mul_zero,sub_zero,abs_zero]
  positivity


end Corner.Drift
