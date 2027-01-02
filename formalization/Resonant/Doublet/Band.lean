module
public import Resonant.Doublet.Error

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}


def cap (S : Scale) (c : ℝ) := 2*c + |S.d|
def speed (v : Normal) (M : Cylinder) := gap v M / 2

lemma pos_speed (hv : Calibrated v) (hm : ModelSmooth M) :
    0 < speed v M := half_pos (pos_gap hv.2.2.2.2.1 hm.1)

structure BandAt (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (c C h : ℝ) : Prop
    extends Fine v M L c C h where
  scale : S.L.potential = v.lower
  bound : Controls ((valid.bound S).problem 0) M h
  size : h ≤ 1
  speed_bound : h * speed v M ≤ 1

namespace BandAt

variable (H : BandAt v M S L c C h)
include H

lemma cluster (hn : NearEnergy v M L c h n 0) (R : Resolution ((H.valid.bound S).problem 0)) :
    Cluster R M h (waveCompare v M h n 0) (h*speed v M) (cap S c) (ix n false) (ix n true) := by
  have hp := H.toFine.positive
  have hc := H.toFine.pos
  refine ⟨H.bound,by unfold speed; linarith only [hp],H.speed_bound,by unfold cap; positivity,
    add_le_add (le_trans (le_abs_self _) (H.toFine.band hn)) (le_abs_self _),?_⟩
  intro k hk
  obtain ⟨m,σ,he⟩ := Azimuth.occurrence k
  have hh := H.labels m 0 σ
  rw [he] at hh
  rw [← OpTime.read_level H.scale (H.valid.bound S) R hh] at hk
  have hh' : m = n := by
    by_contra hx
    unfold speed at hk
    linarith only [hk,hp,H.toFine.external hn hx σ]
  subst m
  have ho : ix n σ = k := by rw [ix,he,Nat.add_sub_cancel]
  cases σ <;> simp [ho]

lemma inside (hn : NearEnergy v M L c h n 0) (σ : Bool) :
    |L h n 0 σ - waveCompare v M h n 0| < h*speed v M := by
  unfold speed
  linarith only [H.toFine.positive,H.error,H.sharp n 0 (H.toFine.lift hn) σ]

def point (hn : NearEnergy v M L c h n 0) : Ripple.Window v M :=
  ⟨h,1,n,H.valid.hp,H.size,H.toFine.momentum hn⟩

lemma center (hn : NearEnergy v M L c h n 0) :
    (H.point hn).center = waveCompare v M h n 0 := by
  simp [point,Ripple.Window.center,Passage.aim,Rungs.bulk,waveCompare]

end BandAt

theorem bands (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hl : Enumerates v M L) (hs : S.L.potential = v.lower) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), BandAt v M S L c C h := by
  have hb := Band.plane hv hd hD hm
  obtain ⟨c,hc,C,hC,hf⟩ := fine hv hm.1 hm.2.1 hl hb hs
    ((Ripple.plane_uniform hv hd hD hm hs).quasi hv.2.2.2.2.1)
  obtain ⟨D,hD',he⟩ := Rungs.small hm.1 (hb.small hv hm.1 hs)
  have ht : Tendsto (fun h => D*Trial.rate h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using Trial.small.const_mul D
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hg := hh.mul_const (speed v M)
  rw [zero_mul] at hg
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hf,he,ht.eventually (ge_mem_nhds (half_pos one_pos)),
    hh.eventually (ge_mem_nhds zero_lt_one),hg.eventually (ge_mem_nhds zero_lt_one)]
    with h ha hx hd' hl' hg'
  have H : Arc S M h (D*Trial.rate h) := ⟨ha.valid,hx,hd'⟩
  refine ⟨ha,hs,fun u => ?_,hl',hg'⟩
  have hm' := H.controls (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) u 0
  rw [Rungs.endpoint] at hm'
  exact hm'


end Corner.Doublet
