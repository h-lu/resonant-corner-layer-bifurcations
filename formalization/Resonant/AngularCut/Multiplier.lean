module
public import Resonant.SmallEnergy.Sizes

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

structure Window (F : Line) : Prop where
  smooth : ContDiff ℝ ∞ F
  per : Function.Periodic F period

def field (F : Line) : Strip.Field := fun p => F p.2
def act (F : Line) := mult (field F)
def complexify (F : Line) (x : ℝ) : ℂ := F x
def point (F : Line) (U : Wave) : Wave := fun z x => (F x:ℂ) * U z x

lemma mult_commute (hF : Good R) {Q : Strip.Field} (hG : Good Q) (e : Meridian.H) :
    mult R (mult Q e) = mult Q (mult R e) := by
  apply Lp.ext
  filter_upwards [hF.mult_ae (mult Q e),hG.mult_ae (mult R e),hF.mult_ae e,hG.mult_ae e]
    with p ha hb hc hd
  rw [ha,hb,hc,hd,mul_left_comm]

namespace Window
variable (H : Window F)
include H

lemma first : Window (deriv F) :=
  ⟨(contDiff_infty_iff_deriv.mp H.smooth).2,Strip.deriv_periodic H.per⟩

lemma circ : Circular (complexify F) :=
  ⟨Complex.ofRealCLM.contDiff.comp H.smooth,H.per.comp Complex.ofReal⟩

lemma bounded : ∃ C > 0, ∀ x, |F x| ≤ C := by
  obtain ⟨C,hC⟩ := (H.per.compact_of_continuous positive.ne'
    H.smooth.continuous).exists_bound_of_continuousOn continuousOn_id
  refine ⟨|C|+1,by positivity,fun x => ?_⟩
  exact (hC (F x) (mem_range_self _)).trans ((le_abs_self C).trans (by linarith))

lemma good : Good (field F) := by
  obtain ⟨C,_,hb⟩ := H.bounded
  exact good_of_bound (H.smooth.continuous.comp continuous_snd) (fun p => hb p.2)

lemma commutes (hR : Good R) (e : Meridian.H) : act F (mult R e) = mult R (act F e) :=
  mult_commute H.good hR e

lemma move (e₁ e₂ : Meridian.H) : ⟪act F e₁,e₂⟫_ℂ = ⟪e₁,act F e₂⟫_ℂ :=
  H.good.symm _ _

lemma norm_bound (hb : ∀ x, |F x| ≤ C) (e : Meridian.H) :
    ‖act F e‖ ≤ C * ‖e‖ := FlatForm.mult_bound H.good (fun p => hb p.2) e

lemma rep (hr : Rep e U) : Rep (act F e) (point F U) := H.good.rep hr

lemma rapid_point (hu : rapidWave U) : rapidWave (point F U) := by
  have ht : ContDiff ℝ ∞ (Function.uncurry (Meridian.angular (complexify F))) :=
    H.circ.smooth.comp contDiff_snd
  have hw : rapidWave (U * Meridian.angular (complexify F)) :=
    ⟨hu.1.mul ht,fun z => (hu.2.1 z).mul H.circ.per,fun i j =>
      (bounds hu j).mul (circle_bound H.circ.smooth H.circ.per) hu.1 ht i⟩
  rw [mul_comm] at hw
  exact hw

lemma pure (hr : Rep e (pureWave S d)) :
    Rep (act F e) (pureWave S (complexify F * d)) := by
  have he := H.rep hr
  rwa [show pureWave S (complexify F * d) = point F (pureWave S d) by
    funext z x; simp only [point,pureWave,tensor,axial,Meridian.angular,Pi.mul_apply,complexify]
    ring]

end Window

end Corner.AngularCut
