module
public import Resonant.FiniteMean.Extract
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {A₀ W : Past N}

namespace History
variable (hs : History v d D V p A₀ W)
include hs

lemma earlier (i : ℕ) (u : Controls) :
    Reference v (p.earlier d u i) D (A₀ i u) ∧
    ∀ w, (∀ j < i, u j = w j) → A₀ i u = A₀ i w :=
  ⟨(hs i).ref.1 u,fun w he => (hs i).ref.2 u w (prefix_same p he)⟩

lemma regular (hd : Geometry d) (hl : Label d D) (hr : ρ < d.r₀)
    (hf : PulseFamily d D U γ ρ Y p) (q : Terms p) (i : ℕ)
    (hh : h ∈ Icc (p.H i/2) (2*p.H i)) (hu : Box u) :
    RegularReferenceAt (p.earlier d u i) (A₀ i u) h ∧
    RegularReferenceAt (p.dataAt d u) (adjusted p d A₀ i u) h := by
  have he : RegularReferenceAt (p.earlier d u i) (A₀ i u) h := ((hs i).small _ hh).1 u
  exact ⟨he,q.regular_adjusted hd hl hr hf hu he⟩

lemma identity (i : ℕ) (hh : h ∈ Icc (p.H i/2) (2*p.H i)) (u : Controls) :
    adjusted p d A₀ i u =ᶠ[𝓝 h] V + (fixed (total p u) + W i u) := by
  filter_upwards [(hs i).near u h hh] with t ht
  rw [adjusted_eq]
  change A₀ i u t + tail p u i = _
  rw [ht]
  simp only [Pi.add_apply,fixed,prefixMap,tail]
  abel

theorem frozen (hd : Geometry d) (hh : Down p.H) (q : Budget p n ε) :
    FrozenError p d A₀ := by
  constructor
  · intro i u hu h ht
    have he := regular_space (((hs i).small h ht).1 u)
    exact q.terms.residual_adjusted hu ((half_pos (hh.1 i)).trans_le ht.1)
      (fun x hx => he x (subset_closure (s := d.Ω) hx))
  intro k l
  obtain ⟨C,hC,ht⟩ := q.delta hd hh k l
  refine ⟨max 1 C,lt_max_of_lt_right hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop k,eventually_ge_atTop l] with i hi hk hl h he
  have h0 := pow_nonneg (hh.1 i).le (3*(p.J+i))
  exact ⟨square_mono (((hs i).small _ he).2 _ hk _ hl)
      (le_mul_of_one_le_left h0 (le_max_left ..)),
    square_mono (hi h he) (mul_le_mul_of_nonneg_right (le_max_right ..) h0)⟩

end History


end Corner.FiniteMean
