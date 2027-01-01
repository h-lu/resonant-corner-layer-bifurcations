module
public import Resonant.PulseIter.Extend

@[expose] public noncomputable section
namespace Corner.PulseIter
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}

lemma update_vanish (hG : Vanish J G) (hf : Vanish J f) (ho : IsOpen J) :
    Vanish J (update d U G f) :=
  ((((hG.add (hf.lap ho)).mul _).sub (hf.mul _)).sub (hf.mul _)).mul _

lemma Solved.bound (hs : Solved T K U χ P Q X) (hz : Zone T K) :
    Uniform d.closed 3 (path P Q X) :=
  supported hs.control hz hs.vanish _

lemma Solved.error (hs : Solved T K U χ P Q X) (hz : Zone T K) (hχ : Gate χ 2 3) (a : ℝ) :
    Uniform d.closed a (path P Q X - update d U (feed T K χ (affine P Q)) (path P Q X)) :=
  supported (hs.accuracy a) hz (hs.vanish.sub
    (update_vanish (feed_off T K hχ _) hs.vanish (gap_open hz))) _

lemma Scheme.omission (hs : Scheme T K U χ) (hp : Increments d K P)
    (hq : Increments d K Q) (a : ℝ) :
    Uniform d.closed a (lap (affine P Q) - feed T K χ (affine P Q)) := by
  have he := omitted hs.geom hs.zone hp hq hs.gate a
  have hr := (affine_bound hp.toFlat hq.toFlat).lap
  have hg := supported (feed_bound hs.geom hs.zone hp hq hs.gate) hs.zone
    (feed_off T K hs.gate _) d.closed
  have ho := hs.geom.isOpen.sdiff hs.zone.compact.isClosed
  have hv : Vanish (univ ×ˢ (d.Ω \ K)) (affine P Q) := by
    intro e t h x hx
    have hm : x ∈ d.closed \ K := ⟨subset_closure hx.2.1,hx.2.2⟩
    simp [affine,hp.support e hm,hq.support e hm]
  have hz : Vanish (univ ×ˢ (d.Ω \ K)) (feed T K χ (affine P Q)) :=
    fun e t h x hx => feed_off T K hs.gate _ e t h x (Or.inl ⟨trivial,hx.2.2⟩)
  have hw := (hv.lap (isOpen_univ.prod ho)).sub hz
  exact fun n => lift_grade (O := d.Ω) (he.plain n) hs.zone.compact.isClosed
    (hr.sub hg).ready (Eventually.of_forall fun _ e t _ hx =>
      hw.germ (isOpen_univ.prod ho) ⟨trivial,hx⟩ e t)

lemma denom_bound (hd : Geometry d) : Est d.closed 0 0 (denom d) :=
  (const_est _ 0 2).times ((fixed_est hd.compact hd.gap_smooth).add
    ((id_est _ 0).lower zero_le_one)) (by norm_num)


end Corner.PulseIter
