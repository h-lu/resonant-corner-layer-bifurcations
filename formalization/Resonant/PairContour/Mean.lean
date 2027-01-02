module
public import Resonant.PairContour.Minor

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {D : E → Op S} {F G : E → graph S.A} {b₀ : E → ℝ}

lemma minorAt (u w : graph S.A) (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun p => minor u w (F p) (G p)) x := by
  exact ((contDiffAt_const.inner ℂ hf).mul (contDiffAt_const.inner ℂ hg)).sub
    ((contDiffAt_const.inner ℂ hg).mul (contDiffAt_const.inner ℂ hf))

lemma smooth (hD : ContDiffAt ℝ ∞ D x) (hp : D x = P.T) (ho : Off R a r)
    (hr : 0 < r) (u w : graph S.A) :
    ContDiffAt ℝ ∞ (fun p => num (D p) a r u w) x ∧
    ContDiffAt ℝ ∞ (fun p => den (D p) a r u w) x := by
  have hs (y : graph S.A) : ContDiffAt ℝ ∞ (fun p => select (D p) a r y) x :=
    selectAt hD contDiffAt_const contDiffAt_const contDiffAt_const (fun θ => by
      rw [hp]
      exact ho.inv hr θ)
  have hf (y : graph S.A) := Orbit.smooth_apply_at hD (hs y)
  have hg (y : graph S.A) := Orbit.smooth_apply_at
    (contDiffAt_const (c := Meridian.base S)) (hs y)
  exact ⟨(minorAt u w (hf u) (hg w)).add (minorAt u w (hg u) (hf w)),
    minorAt u w (hg u) (hg w)⟩

def Witness (T : Op S) (a r b : ℝ) :=
  ∃ (P : Problem S) (R : Resolution P) (i j : ℕ), T = P.T ∧ Off R a r ∧ i ≠ j ∧
    IsPair R a r i j ∧ b = (R.val i + R.val j)/2

lemma Witness.read (H : Witness T a r b) (hr : 0 < r) (hd : den T a r u w ≠ 0) :
    (num T a r u w / den T a r u w).re / 2 = b := by
  obtain ⟨P,R,i,j,rfl,ho,hij,he,rfl⟩ := H
  rw [trace ho hr hij he,mul_div_cancel_right₀ _ hd,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_re]

theorem meanAt (hD : ContDiffAt ℝ ∞ D x) (hr : 0 < r)
    (ht : ∀ᶠ y in 𝓝 x, Witness (D y) a r (b₀ y)) :
    ContDiffAt ℝ ∞ b₀ x := by
  obtain ⟨P,R,i,j,hp,ho,hij,he,_⟩ := ht.self_of_nhds
  obtain ⟨hn,hd⟩ := smooth hD hp ho hr (R.vec i) (R.vec j)
  have hz : den (D x) a r (R.vec i) (R.vec j) ≠ 0 := by
    rw [hp,normalization ho hr hij he]
    exact one_ne_zero
  have hf := (Complex.reCLM.contDiff.contDiffAt.comp x (hn.mul (hd.inv hz))).div_const 2
  apply hf.congr_of_eventuallyEq
  filter_upwards [ht,hd.continuousAt.eventually_ne hz] with y hy hy'
  have hh := hy.read hr hy'
  rw [div_eq_mul_inv (num ..)] at hh
  exact hh.symm

end Corner.PairContour
