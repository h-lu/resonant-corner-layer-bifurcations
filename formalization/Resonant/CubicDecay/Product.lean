module
public import Resonant.CubicDecay.Symbol

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma multiplier (hd : Strip.Valid M h) : Words.Multiplier (blend M h (Band.src M)) := by
  have hi := ((hd.vb.pow 2).div hd.vu (fun _ hp => (hd.valU_pos hp).ne')).sub hd.nzero_in
  have he : blend M h (Band.src M) =
      (fun p => Nzero M p.2) + Strip.mask M h
        (fun p => (Strip.valB M h p)^2 / Strip.valU M h p - Nzero M p.2) := by
    funext p
    rw [← Prod.mk.eta (p := p),value]
    simp only [Corner.multiplier,Pi.add_apply,Strip.mask,Strip.valB,Strip.valU,Strip.radius]
    ring
  refine ⟨by rw [he]; exact (hd.nzero_smooth.comp contDiff_snd).add (hi.masked hd).smooth,?_⟩
  intro f hf
  have he' : Strip.asWave (blend M h (Band.src M)) * f =
      fun z x => (Corner.multiplier M h z x : ℂ) * f z x := by
    funext z x
    simp [Strip.asWave,value]
  rw [he']
  exact hd.mult_rapid hf

lemma product (hm : ModelSmooth M) (hP : Band.Smooth P)
    (hp : ∀ᶠ i in R.l, Words.Multiplier (blend M (R.h i) P))
    (hf : Slow R F) : Slow R (fun i => Strip.asWave (blend M (R.h i) P) * F i) := by
  intro n
  induction n generalizing P F with
  | zero =>
    obtain ⟨C,hC,hc⟩ := blend_bound hm hP
    obtain ⟨D,hD,hd⟩ := hf.base
    refine ⟨C*D,by positivity,?_⟩
    filter_upwards [R.down.eventually hc,hp,hd] with i hi hu ht
    have hv (z x : ℝ) : ‖(Strip.asWave (blend M (R.h i) P) * F i) z x‖ ≤ C * ‖F i z x‖ := by
      rw [Pi.mul_apply,Pi.mul_apply,norm_mul,Strip.asWave,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hi _) (norm_nonneg _)
    exact ⟨hu.2 ht.1,(Carrier.monotone_norm (hu.2 ht.1) ht.1 hv).trans
      (mul_le_mul_of_nonneg_left ht.2.1 hC.le),fun z x => (hv z x).trans
        (mul_le_mul_of_nonneg_left (ht.2.2 z x) hC.le)⟩
  | succ n ih =>
    have ht := R.down.eventually (blend_step hm hP)
    have hq : ∀ᶠ i in R.l, Words.Multiplier (blend M (R.h i) (slope .angle P)) := by
      filter_upwards [ht,hp] with i hi hj
      rw [← hi hj]
      exact hj.slope' _
    refine ((ih (hP.partial (0,1)) hq hf).add (ih hP hp hf.step)).congr ?_
    filter_upwards [ht,hp,hq,hf.rapid] with i hi hj hk hl
    have he := leibniz hj.1 .angle hl
    rw [hi hj] at he
    rw [Function.iterate_succ_apply,show dx _ = _ from he,gen,
      iterate_add (hk.2 hl) (hj.2 (dx_rapid hl))]
    rfl

lemma Slow.source (hf : Slow R F) (hm : ModelSmooth M) :
    Slow R (fun i => Carrier.mult M (R.h i) (F i)) := by
  have h := product hm (Band.src_smooth (Strip.frame hm))
    ((R.down.eventually (Strip.valid hm)).mono fun _ hi => multiplier hi) hf
  simp only [Strip.asWave,value,Pi.mul_def] at h
  exact h

end Corner.CubicDecay
