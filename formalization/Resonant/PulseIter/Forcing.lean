module
public import Resonant.PulseIter.Support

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

def crop (K : Set (E N)) (f : Batch ι N) : Batch ι N := fun e t h => K.indicator (f e t h)

def feed (T : Collar d) (K : Set (E N)) (χ : Line) (f : Batch ι N) :=
  PulseBatch.lift (1 - mask T χ) * crop K (lap f)

lemma feed_off (T : Collar d) (K : Set (E N)) (hχ : Gate χ 2 3) (f : Batch ι N) :
    Vanish (gap T K) (feed T K χ f) := by
  intro e t h x hx
  rcases hx with hx|hx
  · simp [feed,crop,indicator_of_notMem hx.2]
  simp [feed,PulseBatch.lift,core_on hχ hx]

lemma cropped (hd : Geometry d) (hz : Zone T K) (hp : Increments d K P)
    (hq : Increments d K Q) : LocalEq K (lap (affine P Q)) (crop K (lap (affine P Q))) := by
  refine Eventually.of_forall fun h e t x hx => ?_
  have hm : x ∈ d.Ω := (T.local_info _ (hz.inside hx)).1
  filter_upwards [continuousAt_snd.eventually (hd.isOpen.eventually_mem hm)] with
    ⟨⟨s,r⟩,y⟩ hy
  by_cases he : y ∈ K
  · exact (indicator_of_mem he _).symm
  have hg : affine P Q e s r =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hd.isOpen.eventually_mem hy,hz.compact.isClosed.isOpen_compl.eventually_mem he]
      with z hz hs
    have ht : z ∈ d.closed \ K := ⟨subset_closure hz,hs⟩
    simp only [affine,Pi.add_apply,Pi.smul_apply,hp.support e ht,hq.support e ht,
      Pi.zero_apply,smul_zero,add_zero]
  have hh := InnerProductSpace.laplacian_congr_nhds hg
  rw [InnerProductSpace.laplacian_const] at hh
  exact hh.eq_of_nhds.trans (indicator_of_notMem he _).symm

lemma feed_local (hd : Geometry d) (hz : Zone T K) (hp : Increments d K P)
    (hq : Increments d K Q) (χ : Line) : LocalEq K (PulseBatch.lift (1-mask T χ) * lap (affine P Q))
      (feed T K χ (affine P Q)) := by
  filter_upwards [cropped hd hz hp hq] with h he e t x hx
  exact (he e t x hx).mono fun _ hh => congrArg (_ * ·) hh

lemma feed_bound (hd : Geometry d) (hz : Zone T K) (hp : Increments d K P)
    (hq : Increments d K Q) (hχ : Gate χ 2 3) :
    Fast K T.ρ 0 (feed T K χ (affine P Q)) := by
  have he := (hp.toFlat.fast hq.toFlat hd hz).lap
  exact (he.by_coeff (hz.outer hχ) (by norm_num)).congr (feed_local hd hz hp hq χ)

lemma omitted (hd : Geometry d) (hz : Zone T K) (hp : Increments d K P)
    (hq : Increments d K Q) (hχ : Gate χ 2 3) (a : ℝ) :
    Fast K T.ρ a (lap (affine P Q) - feed T K χ (affine P Q)) := by
  have he := (hp.toFlat.fast hq.toFlat hd hz).lap
  apply (he.by_coeff (hz.mask hχ a) (c := a) (by simp)).congr
  filter_upwards [feed_local hd hz hp hq χ] with h hv e t x hx
  filter_upwards [hv e t x hx] with z he
  simp only [view,Pi.sub_apply,Pi.mul_apply,PulseBatch.lift,Pi.one_apply] at he ⊢
  rw [← he]
  ring


end Corner.PulseIter
