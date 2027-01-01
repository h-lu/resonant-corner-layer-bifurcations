module
public import Resonant.Annulus.Prefix
public import Resonant.Annulus.Delta
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
variable {A₀ : Past N}
open Physical

lemma adjusted_eq (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (u : Controls) :
    adjusted p d A₀ i u = fun h => A₀ i u h + tail p u i := by
  funext h
  rw [adjusted,← diff_mean p d]
  abel

lemma regular_space (hr : RegularReferenceAt d U h) : Smooth d.closed (U h) :=
  fun x hx => (hr.2 x hx).comp (f := fun y => (h,y)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma Terms.regular_adjusted (q : Terms p) (hd : Geometry d) (hl : Label d D)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y p) (hu : Box u)
    (ha : RegularReferenceAt (p.earlier d u i) (A₀ i u) h) :
    RegularReferenceAt (p.dataAt d u) (adjusted p d A₀ i u) h := by
  rw [adjusted_eq]
  have ht := q.tail_reg hu i
  constructor
  · intro x hx ν hν
    have hm : x ∈ (p.earlier d u i).closed :=
      frontier_subset_closure (s := d.Ω) hx
    rw [fderiv_add ((regular_space ha x hm).differentiableAt (by simp))
      (ht.differentiable (by simp) x),add_apply,
      ha.1 _ hx _ hν,q.tail_neumann hd hl hr hf hu i _ hx _ hν,add_zero]
  intro x hx
  exact (ha.2 _ hx).add (ht.contDiffAt.comp (h,x) contDiffAt_snd)

lemma Terms.residual_adjusted (q : Terms p) (hu : Box u) (hh : 0 < h)
    (ha : Smooth d.Ω (A₀ i u h)) :
    EqOn (residual (p.dataAt d u) (adjusted p d A₀ i u) h)
      (residual (p.earlier d u i) (A₀ i u) h - deltaTail p d i u h) d.Ω := by
  intro x hx
  have he : Lap (A₀ i u h + tail p u i) x = Lap (A₀ i u h) x + Lap (tail p u i) x :=
    ((ha _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add
      ((q.tail_reg hu i).contDiffAt.of_le (by simp))
  have hp : tail p u i x = (p.dataAt d u).p x - (p.earlier d u i).p x :=
    congrFun (diff_mean p d u i).symm x
  rw [adjusted_eq,Pi.sub_apply,deltaTail,diff_mean,Pi.smul_apply,smul_eq_mul]
  simp only [residual,F,he,Pi.add_apply,hp,show (p.dataAt d u).q = (p.earlier d u i).q from rfl]
  field_simp
  ring


end Corner.Annulus
