module
public import Resonant.FiniteMean.Support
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

def input (d : Data N) (P : Controls → Field N) (u : Controls) := d.mean (d.p + P u)
def held (P : Controls → Field N) : Controls → Family N := fun u => fixed (P u)

namespace Coefficients
variable (B : Coefficients d U K) {P : Controls → Field N}

def trial (P : Controls → Field N) (n : ℕ) : Controls → Family N :=
  lift U + (held P + B.iter (held P) n)

lemma regular (hd : Geometry d) (hk : K ⊆ d.Ω) (hs : SmoothN d U)
    (hp : Bound d.closed 0 (held P)) (ho : OnRing K (held P)) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, RegularReferenceAt (input d P u) (B.trial P n u) h := by
  have hb := hp.add ((B.control hp n).lower (by norm_num))
  have hu := ho.add (B.supported ho n)
  filter_upwards [hs,hb.nice] with h hh ht u
  refine ⟨?_,fun x hx => (hh.2 x hx).add (ht x hx u)⟩
  intro x hx ν hν
  have hm : x ∈ d.closed := frontier_subset_closure (s := d.Ω) hx
  have h₁ : ContDiffAt ℝ ∞ (joint U) (h,x) := hh.2 x hm
  change fderiv ℝ (U h + (held P + B.iter (held P) n) u h) x ν = _
  rw [fderiv_add ((at_x h₁).differentiableAt (by simp))
    ((at_x (ht _ hm u)).differentiableAt (by simp)),add_apply,hh.1 x hx ν hν,
    hu.neumann hk hd u h x hx ν hν,add_zero]

lemma error_eq (hs : Nice d.closed U) (hp : Bound d.closed 0 (held P))
    (ho : OnRing K (held P)) (n : ℕ) :
    Agree d.closed (lift (Corner.residual d U) + (fun u h x =>
      (lift B.lead * (B.iter (held P) n - B.iter (held P) (n+1))) u h x / h^2))
      (fun u => Corner.residual (input d P u) (B.trial P n u)) := by
  have hb := hp.add ((B.control hp n).lower (by norm_num))
  filter_upwards [hs.near_two,hb.finite_order 2] with h hh ht x hx
  filter_upwards [hh x hx,ht x hx] with ⟨s,y⟩ h₁ h₂ u
  let W := B.iter (held P) n
  have he : ContDiffAt ℝ 2 (P u + W u s) y :=
    (h₂ u).comp (f := fun z => (s,z)) y (contDiffAt_const.prodMk contDiffAt_id)
  have hl : Lap (U s + (P u + W u s)) y = Lap (U s) y + Lap (P u + W u s) y :=
    h₁.laplacian_add he
  change Corner.residual d U s y + B.lead s y * (W u s y - B.step (held P) W u s y) / s^2 =
    Corner.F (input d P u) s (U s + (P u + W u s)) y / s^2
  rw [B.cancel ho (B.supported ho n),Corner.residual,← add_div]
  simp only [Corner.F,hl,input,Data.mean,Pi.add_apply,held,fixed,W]
  ring

theorem error (hs : Nice d.closed U)
    (hr : ∀ a, Est d.closed 0 a (Corner.residual d U))
    (hp : Bound d.closed 0 (held P)) (ho : OnRing K (held P)) (n : ℕ) :
    Bound d.closed ((n:ℝ)+1)
      (fun u => Corner.residual (input d P u) (B.trial P n u)) := by
  have he := (B.increments hp n).neg
  rw [neg_sub] at he
  have ht := ((Bound.const B.basic).mul he).div_sq
  rw [show 0+((n:ℝ)+3)-2 = (n:ℝ)+1 by ring] at ht
  exact ((Bound.const (hr _)).add ht).congr (B.error_eq hs hp ho n)
end Coefficients


end Corner.FiniteMean
