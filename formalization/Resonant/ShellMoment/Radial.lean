module
public import Resonant.ShellMoment.Multiplier

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting
open Shell ShellRadial RadialGround ShellLevels ShellInvariant
variable {F Y u w : Line} {p : Field N} {δ μ L : ℝ} {D : Built v (0 : Field N) R}

def mult (F : Line) (h : ℝ) (u : Line) : Line := fun r => F ((r-1)/h) * u r

lemma mult_cont (hf : Continuous F) (hu : ContinuousOn u band) (h : ℝ) :
    ContinuousOn (mult F h u) band :=
  (hf.comp (show Continuous (fun r : ℝ => (r-1)/h) by fun_prop)).continuousOn.mul hu

lemma mult_pair (hN : 2 ≤ N) (hp : Zonal N l p) (h : ℝ)
    (hf : Continuous F) (hu : ContinuousOn u band) :
    (∫ x in (shell N).Ω, (F (stretch (shell N) h x) * angularLift u p x)^2) =
      dot N (mult F h u) (mult F h u) := by
  have he (x : E N) : F (stretch (shell N) h x) * angularLift u p x =
      angularLift (mult F h u) p x := (mul_assoc _ _ _).symm
  have hh : Angular.br p p = 1 := by
    simpa only [Angular.br,ShellPolar.avg,Pi.mul_apply,sq] using hp.2.2.2.2.1
  have hc := mult_cont hf hu h
  have ht := hp.1.continuous.continuousOn (s := sphere N)
  simp only [he,sq]
  exact (lift_pair hN hc hc ht ht).trans (by rw [hh,mul_one]; rfl)

lemma weighted (hN : 3 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hf : Continuous F) (hg : PolynomialGrowth F) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      ∀ l, S.val l ≤ 1 → dot N (mult F h (S.state l)) (mult F h (S.state l)) ≤ M := by
  have hd := geometry (N := N) (by omega)
  have hr := D.reference hv hd
  obtain ⟨M,hM,he⟩ := polynomial hd hr.1 hr.2.2.1 hg
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with h hh δ S l hl
  have hp := Harmonic.zonal hN l
  have hu : Angular.br (Harmonic.normalized (pole N) l) (Harmonic.normalized (pole N) l) = 1 := by
    simpa only [Angular.br,ShellPolar.avg,Pi.mul_apply,sq] using hp.2.2.2.2.1
  have hm := (S.ground l).toUnitState.mode S.dim S.pos S.pot ⟨hp.1,hp.2.1,hp.2.2.1⟩ hu
  rw [← mult_pair S.dim hp h hf (S.ground l).cont]
  exact hh _ _ hm hl _ (fun x hx => (hf.continuousAt.comp
    (f := stretch (shell N) h) ((hd.gap_smooth _ hx).continuousAt.div_const h)).continuousWithinAt)
      (fun _ _ => le_rfl)

end Corner.ShellMoment
