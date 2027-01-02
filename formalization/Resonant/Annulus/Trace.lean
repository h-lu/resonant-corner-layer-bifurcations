module
public import Resonant.Annulus.Fields
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}

namespace Frame
variable (A : Frame d D ρ)

lemma both_at (hl : Label d D) (hr : Radii d χ₁ χ₂ a b) (hh : 0 < h) (hb : b*h < ρ)
    (hy : y ∈ D) (ht : t ∈ Ioo 0 d.r₀) (ψ : Field N) :
    let x := d.atR y t
    let z := d.κ y ^ (1/3:ℝ) * t / h
    A.first χ₁ h ψ x = d.κ y^(-2/3:ℝ)*χ₁ z*ψ x ∧ A.second χ₂ h x = χ₂ z := by
  by_cases ht' : t ≤ ρ
  · have ht'' := (abs_of_pos ht.1).le.trans ht'
    have hg := A.inner.on _ ⟨y,hy,t,abs_le.mp ht'',rfl⟩
    obtain ⟨hp,hc⟩ := read_coord hl A.outerCut A.tube hy (ht''.trans A.inner.lt.le)
    simp only [first,second,Pi.mul_apply,hg,one_mul,rescale,phase,factor,hp,hc]
    exact ⟨mul_comm ..,trivial⟩
  have hx : d.atR y t ∉ d.tube D (Icc (a*h) (b*h)) := by
    rintro ⟨z,hz,u,hu,he⟩
    have hu' := (abs_of_pos ((mul_pos hr.pos hh).trans_le hu.1)).trans_lt
      (hu.2.trans_lt (hb.trans (A.inner.lt.trans (A.inner.stop.trans A.tube.radius))))
    have hi := (A.tube.inverse _ (hl.1 hz) _ hu').1
    rw [← he,(A.tube.inverse _ (hl.1 hy) _
      ((abs_of_pos ht.1).trans_lt (ht.2.trans A.tube.radius))).1] at hi
    exact ht' (hi.trans_le (hu.2.trans hb.le))
  have hzero (χ) (hχ : χ ∈ ({χ₁,χ₂} : Set Line)) :
      χ (d.κ y ^ (1/3:ℝ)*t/h) = 0 := by
    by_contra he
    exact ht' ((hr.bounds _ hχ _ (hl.1 hy) _ hh _ he).2.trans hb.le)
  have he := A.both_off hl hr hh hx ψ
  simp only [he.1,he.2,hzero χ₁ (by simp),hzero χ₂ (by simp),mul_zero,zero_mul,and_self]

end Frame

end Corner.Annulus
