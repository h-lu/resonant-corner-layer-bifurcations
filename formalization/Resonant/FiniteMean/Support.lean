module
public import Resonant.FiniteMean.Step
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

def OnRing (K : Set (E N)) (G : Controls → Family N) :=
  ∀ x ∉ K, ∀ u h, G u h =ᶠ[𝓝 x] 0

lemma OnRing.add (hf : OnRing K F) (hg : OnRing K G) : OnRing K (F+G) := by
  intro x hx u h
  simpa only [Pi.add_apply,add_zero] using (hf x hx u h).add (hg x hx u h)

lemma OnRing.sub (hf : OnRing K F) (hg : OnRing K G) : OnRing K (F-G) := by
  intro x hx u h
  simpa only [Pi.sub_apply,sub_zero] using (hf x hx u h).sub (hg x hx u h)

lemma OnRing.mul (hf : OnRing K F) (G : Controls → Family N) : OnRing K (G*F) := by
  intro x hx u h
  filter_upwards [hf x hx u h] with y hy
  simp only [Pi.mul_apply,hy,Pi.zero_apply,mul_zero]

lemma OnRing.lap (hf : OnRing K F) : OnRing K (lap F) := by
  intro x hx u h
  have he := InnerProductSpace.laplacian_congr_nhds (hf x hx u h)
  rw [show (0 : Field N) = fun _ => (0:ℝ) from rfl,InnerProductSpace.laplacian_const] at he
  exact he

lemma OnRing.neumann (hf : OnRing K F) (hk : K ⊆ d.Ω) (hd : Geometry d) (u : Controls) (h : ℝ) :
    Neumann d (F u h) := by
  intro x hx ν _
  rw [hd.isOpen.frontier_eq] at hx
  rw [(hf x (fun h => hx.2 (hk h)) u h).fderiv_eq]
  simp

namespace Coefficients
variable (B : Coefficients d U K)

lemma supported (hg : OnRing K G) (n : ℕ) : OnRing K (B.iter G n) := by
  induction n with
  | zero => exact fun _ _ _ _ => EventuallyEq.rfl
  | succ n ih =>
    exact ((((hg.add ih).lap.mul _).sub (ih.mul _)).sub (ih.mul _)).mul _

lemma cancel (hg : OnRing K G) (hf : OnRing K F) (u : Controls) (h : ℝ) (x : E N) :
    B.lead h x * (F u h x - B.step G F u h x) =
      -(h^3) * Lap (G u h + F u h) x +
        (2*(U h x-d.p x) + F u h x) * F u h x := by
  change B.lead h x * (F u h x - B.inv h x *
    (h^3 * Lap (G u h + F u h) x - B.err h x * F u h x - F u h x * F u h x)) = _
  by_cases hx : x ∈ K
  · rw [mul_sub,← mul_assoc (B.lead h x), B.inverse h x hx,← B.exact h x hx]
    ring
  · have he : Lap (G u h + F u h) x = 0 := ((hg.add hf).lap x hx u h).eq_of_nhds
    have hz : F u h x = 0 := (hf x hx u h).eq_of_nhds
    simp [he,hz]

end Coefficients


end Corner.FiniteMean
