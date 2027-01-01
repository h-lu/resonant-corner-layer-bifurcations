module
public import Resonant.Zoom.Slice

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}



def sample (a : ι → E N) (h c : ι → ℝ) (A : ι → Field N) :=
  fun i z => c i * zoom (a i) (h i) (A i) z

def rail (d : Data N) (b x : E N) (h r : ℝ) (z : E N) :=
  x + z + (r • d.normal (b+h • z) + -(r • d.normal b))

lemma View.normal (V : View l d b h y) (hd : Geometry d) :
    Tendsto (fun i => d.normal (b i)) l (𝓝 (d.normal y)) :=
  (normal_inf hd V.base).continuousAt.tendsto.comp V.tend

namespace Slice
variable (S : Slice l d a h y x b r s)
include S

lemma short (hd : Geometry d) : ∀ᶠ i in l, |h i*r i| < d.r₀ := by
  have ht : Tendsto (fun i => |h i*r i|) l (𝓝 0) := by
    simpa using (S.view.zero.mul S.level).abs
  exact ht.eventually (Iio_mem_nhds hd.tube.1)

lemma rail_germ (hd : Geometry d) (n : ℕ) :
    Germ l (fun _ => 0) 0 n (fun i => rail d (b i) x (h i) (r i)) (fun z => x+z) := by
  have hh := germ_zoom S.view.tend S.view.zero
    (tendsto_const_nhds (x := (0:E N))) n
  have hn := hh.follow (Germ.fixed (m₀ := d.normal) hh.val
    (S.view.center.mono fun i hi => normal_inf hd (by simpa))
    (normal_inf hd (by simpa using S.view.base)))
  have hv := (Germ.const S.level).smul hn
  have hk := hv.add (Germ.const (S.level.smul (S.view.normal hd)).neg)
  refine (((Germ.const (tendsto_const_nhds (x := x))).add (Germ.id tendsto_const_nhds)).add hk).congr ?_ ?_
  · exact Eventually.of_forall fun _ => EventuallyEq.rfl
  · exact Eventually.of_forall fun _ => by simp

lemma rail_rep :
    ∀ᶠ i in l, ∀ z, d.atR (b i + h i • z) (h i*r i) =
      a i + h i • rail d (b i) x (h i) (r i) z := by
  filter_upwards [S.rep] with i hi z
  unfold Data.atR at hi ⊢
  rw [rail,smul_add,smul_add,smul_add,smul_neg,← mul_smul,← mul_smul]
  rw [← add_assoc (a i),← add_assoc (a i),← hi]
  abel

lemma pull (hd : Geometry d) (ha : ∀ n, Germ l (fun i => rail d (b i) x (h i) (r i) 0)
    (x+0) n (sample a h c A) f) (k : ℕ) :
    Germ l (fun _ => 0) 0 k
      (fun i z => c i * A i (d.atR (b i+h i • z) (h i*r i))) (fun z => f (x+z)) := by
  refine ((S.rail_germ hd k).follow (ha k)).congr ?_ EventuallyEq.rfl
  filter_upwards [S.rail_rep] with i hi
  exact Eventually.of_forall fun z => by dsimp only; rw [hi]; rfl

lemma scaled (hd : Geometry d) (ha : BoundedJets l (sample a h c A)) {U : Ultrafilter ι}
    (hu : l = U) (n : ℕ) (v : E N) :
    Tendsto (fun i => h i^n*c i*
      cov d (fun w => A i (d.atR w (h i*r i))) n (b i) (fun _ => v)) l
      (𝓝 (dir (proj (d.normal y) v) (limF U (sample a h c A)) n x)) := by
  subst l
  have hm := S.pull hd (fun k => ha.germ (S.rail_germ hd 0).val k)
  have hp := projecting hd S.view.tend S.view.zero (tendsto_const_nhds (x := (0:E N)))
    S.view.base (by simpa using S.view.center)
  have ht := (ten_germ tendsto_const_nhds hp hm
    (tendsto_const_nhds (x := (fun _ : Fin n => v))) 0).val
  have he (i) :
      ten (plane d (b i) (h i)) (fun z => c i*A i (d.atR (b i+h i • z) (h i*r i))) n
        (0,fun _ => v) =
      h i^n*c i*cov d (fun w => A i (d.atR w (h i*r i))) n (b i) (fun _ => v) := by
    simpa only [smul_zero,add_zero,zoom] using ten_zoom d (b i) 0 (h i) (c i)
      (fun w => A i (d.atR w (h i*r i))) n (fun _ => v)
  have h0 := diagonal (normal_norm hd S.view.base) x v (limF U (sample a h c A)) n 0
  simp only [add_zero] at h0
  rw [← h0]
  exact ht.congr' (Eventually.of_forall he)
end Slice

end Corner.Zoom

