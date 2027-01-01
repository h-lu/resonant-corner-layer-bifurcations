module
public import Resonant.Drift.Product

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
open PulsePrep Folds Reduce
variable {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {Z₀' : ℝ → Field N} {u : Field N}
open Slow FiniteMean
variable {V₀ : Family N} {r₀ r₁ : Controls}

lemma off_core (q : History v d D V p A₀ W₀) (hh : Down p.H)
    (hd : Geometry d) (hl : Label d D) (hx : x ∈ Locality.coreTube d D (p.H i)) (r : Controls) :
    (fun t => W₀ i r t x) = fun _ => 0 := by
  obtain ⟨a,ha,b,_,hoff⟩ := (q i).off
  have hm : surfDist d x ≤ Real.sqrt (p.H i) := by
    obtain ⟨y,hy,t,ht,rfl⟩ := hx
    exact (infDist_le_dist_of_mem (hl.1 hy)).trans
      ((tube_distance hd (hl.1 hy) t).trans_le (abs_le.mpr ht))
  have he : x ∉ ann d a b := fun h => (not_lt_of_ge h.1)
    (hm.trans_lt ((Real.sqrt_le_sqrt (by linarith [hh.1 i])).trans_lt ha))
  exact funext fun t => (hoff _ he r t).eq_of_nhds

lemma exact_core (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) :
    ∀ᶠ i in atTop, ∀ r x, x ∈ d.closed → x ∈ Locality.coreTube d D (p.H i) →
      adjustedRate p d A₀ i r x = rate d V (p.H i) x := by
  have hh := q.built.1
  filter_upwards [(center_limit hh).eventually q.baseline.ref.1] with i hi r x hx hk
  apply sub_eq_zero.mp
  rw [offset q (hi.2 x hx) hx r,off_core q.past hh hd hl hk,Slow.off_core q.past hh hd hl hk]
  simp [logD]

lemma close (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hw : Reference v d D V₀) :
    ∃ C > 0, ∀ n : ℕ, ∀ᶠ i in atTop, ∀ r, Box r →
      ClosePotential d D n C (p.H i) (adjustedRate p d A₀ i r) (rate d V₀ (p.H i)) := by
  obtain ⟨c,hc,h₁⟩ := global hd q.baseline.ref.2.2.1
  obtain ⟨b,hb,h₂⟩ := global hd hw.2.2.1
  have hh := q.built.1
  have ht := center_limit hh
  refine ⟨8+c+b,by positivity,fun n => ?_⟩
  filter_upwards [ht.eventually h₁,ht.eventually h₂,ht.eventually RefBuild.small,
    ht.eventually (core hv hd hl q.baseline.ref hw (n+1)),frozen_bound q hd hl,exact_core q hd hl]
    with i h₁ h₂ h₀ he hf hg r hr
  have hp := hh.1 i
  constructor
  · intro x hx
    rw [add_div,add_div]
    refine (abs_sub ..).trans (add_le_add ?_ (h₂ x hx))
    have hz := hf r hr x hx
    rw [Pi.sub_apply] at hz
    have ht' : 8*p.H i ≤ 8/p.H i := by
      rw [le_div_iff₀ hp]
      nlinarith [h₀.2]
    linarith only [abs_sub_abs_le_abs_sub (adjustedRate p d A₀ i r x) (rate d V (p.H i) x),
      hz,ht',h₁ x hx]
  intro x hx hk
  rw [hg r x hx hk]
  exact (he x hx hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))



theorem approx (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (s₀ : Patch d D T K) (hw : RefBuild.Tube v d D T W)
    (hp : Preliminary d T W V₀) (hy : SeriesBound T K Y) (n : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ r, Box r →
      SupLE d (adjustedRate p d A₀ i r * innerSum T.ρ Y n (p.H i) -
        innerSum T.ρ (combined W Y) n (p.H i)) (C*(p.H i)^(n+1)) := by
  obtain ⟨c,hc,he⟩ := close q hv s₀.geo s₀.label (reference hv s₀.geo s₀.label hw hp)
  obtain ⟨a,ha,ht⟩ := hy.change_bound s₀ hc n
  obtain ⟨b,hb,hu⟩ := canonical s₀ hw hp hy n
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [he n,(center_limit q.built.1).eventually (hu.and RefBuild.small)]
    with i hi hh r hr x hx
  have h₁ := ht _ ⟨hh.2.1,hh.2.2.le⟩ _ _ (hi r hr) x hx
  have h₂ := hh.1 x hx
  simp only [Pi.sub_apply,Pi.mul_apply] at h₂ ⊢
  rw [add_mul]
  simpa only [sub_mul,sub_add_sub_cancel] using (abs_add_le ..).trans (add_le_add h₁ h₂)


end Corner.Drift
