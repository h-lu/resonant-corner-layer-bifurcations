module
public import Resonant.Slow.Mixed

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
open PulsePrep Folds Reduce
variable {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {Z₀' : ℝ → Field N} {u : Field N}

open FiniteMean
variable {r₀ r₁ : Controls} {V₀ : Family N}

def frozen (d : Data N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  Z (p.dataAt d r) (adjusted p d A₀ i r) (p.H i)

lemma potential_eq (q : History v d D V p A₀ W₀) (hh : Down p.H) (i : ℕ)
    (r : Controls) (x : E N) :
    frozen d p A₀ i r x = Z d V (p.H i) x + (2 / p.H i)*W₀ i r (p.H i) x := by
  rw [frozen,Z,(q.identity i (middle hh i) r).eq_of_nhds,Annulus.final_mean]
  simp only [Z,Pi.add_apply,fixed]
  ring

lemma off_core (q : History v d D V p A₀ W₀) (hh : Down p.H)
    (hd : Geometry d) (hl : Label d D) (hx : x ∈ Locality.coreTube d D (p.H i)) (r : Controls) :
    W₀ i r (p.H i) x = 0 := by
  obtain ⟨a,ha,b,_,hoff⟩ := (q i).off
  have hm : surfDist d x ≤ Real.sqrt (p.H i) := by
    obtain ⟨y,hy,t,ht,rfl⟩ := hx
    exact (infDist_le_dist_of_mem (hl.1 hy)).trans
      ((tube_distance hd (hl.1 hy) t).trans_le (abs_le.mpr ht))
  have he : x ∉ ann d a b := fun h => (not_lt_of_ge h.1)
    (hm.trans_lt ((Real.sqrt_le_sqrt (by linarith [hh.1 i])).trans_lt ha))
  exact (hoff _ he r _).eq_of_nhds

lemma correction (q : History v d D V p A₀ W₀) (hh : Down p.H) (hd : Geometry d)
    (hl : Label d D) (hr : Box r₀) (hu : Box r₁) (i : ℕ) :
    Smooth d.closed (W₀ i r₀ (p.H i)) ∧ SupLE d (W₀ i r₀ (p.H i)) (p.H i^2) ∧
    ∃ f, FieldVariation d d.closed (fun t => W₀ i (move r₀ r₁ t) (p.H i)) f ∧
      SupLE d f (p.H i^2) ∧ EqOn f 0 (d.closed ∩ Locality.coreTube d D (p.H i)) := by
  have h := (q i).size _ (middle hh i) 0 (Nat.zero_le _) 0 (Nat.zero_le _) r₀ hr
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at h
  obtain ⟨f,hf,hb⟩ := h.2.2 r₁ hu
  refine ⟨h.1,h.2.1,f,hf,hb,fun x hx => ?_⟩
  have ht := hf.2.1.1 x hx.1
  simp only [off_core q hh hd hl hx.2] at ht
  exact ht.unique (hasDerivAt_const ..)

lemma close (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hp : Reference v d D V₀) :
    ∃ C > 0, ∀ n : ℕ, ∀ᶠ i in atTop, ∀ r, Box r →
      ClosePotential d D n C (p.H i) (frozen d p A₀ i r) (Z d V₀ (p.H i)) := by
  obtain ⟨C,hC,he⟩ := compare_reference hv hd hl q.baseline.ref hp
  refine ⟨C+2,by positivity,fun n => ?_⟩
  have hh := q.built.1
  filter_upwards [(center_limit hh).eventually ((he n).and small)] with i hi r hr
  have hz := (correction q.past hh hd hl hr hr i).2.1
  have h₀ := hh.1 i
  constructor
  · intro x hx
    rw [potential_eq q.past hh,add_sub_right_comm,add_div]
    refine (abs_add_le ..).trans (add_le_add (hi.1.1 x hx) ?_)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2/p.H i)]
    exact mul_le_of_le_one_right (by positivity)
      ((hz x hx).trans (pow_le_one₀ h₀.le hi.2.2.le))
  intro x hx hk
  rw [potential_eq q.past hh,off_core q.past hh hd hl hk,mul_zero,add_zero]
  exact (hi.1.2 x hx hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))


end Corner.Slow
