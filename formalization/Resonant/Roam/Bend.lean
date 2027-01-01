module
public import Resonant.Roam.Weighted

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

lemma View.bend_germ (V : View l P d a h y) (k : ℕ) :
    Germ l (fun _ => 0) 0 k (fun i => bend (P i) (a i) (h i)) (fderiv ℝ d.normal y) := by
  have hr : ∀ᶠ i in l, ContDiffAt ℝ ∞ (bend (P i) (a i) (h i)) 0 := by
    filter_upwards [V.center] with i hi
    have ht : ContDiffAt ℝ ∞ (P i).normal (a i+h i • (0:E N)) := by
      simpa using normal_inf (V.flow.valid i) hi
    exact (contDiffAt_const (c := (h i)⁻¹)).smul ((ht.comp (f := fun x => a i+h i • x) 0
      (by fun_prop)).sub contDiffAt_const)
  have hv : Tendsto (fun i => bend (P i) (a i) (h i) 0) l (𝓝 (fderiv ℝ d.normal y 0)) := by
    simp [bend]; exact tendsto_const_nhds
  refine ⟨hr,ContinuousLinearMap.contDiff _ |>.contDiffAt,?_⟩
  cases k with
  | zero => exact hv
  | succ k =>
    refine ⟨hv,?_⟩
    have ht := germ_zoom V.tend V.zero (tendsto_const_nhds (x := (0:E N))) k
    have hh := ht.follow (w := fun i => fderiv ℝ (P i).normal)
      (w₀ := fderiv ℝ d.normal) (by simpa using (V.frame (k+1)).der)
    refine (hh.congr (g := fun i => fderiv ℝ (bend (P i) (a i) (h i)))
      (g₀ := fderiv ℝ (fderiv ℝ d.normal y)) ?_ ?_).jets
    · exact V.pos.mono fun i hi => Eventually.of_forall fun x => (bend_deriv (P i) (a i) hi x).symm
    · exact Eventually.of_forall fun x => by simp

lemma View.offset_jet (V : View U P d a h y) (hr : Tendsto r U (𝓝 s))
    (hA : BoundedJets U (sample (fun i => (P i).atR (a i) (r i)) h c A)) :
    ∃ f, ∀ k, Germ U (fun _ => 0) 0 k (fun i z => c i * A i ((P i).atR (a i+h i • z) (r i))) f := by
  let p := fun i => (P i).atR (a i) (r i)
  let g := limF U (sample p h c A)
  let q := fun x => x + s • fderiv ℝ d.normal y x
  have hh (k) : Germ U (fun _ => 0) 0 k (fun i => Zoom.offset (P i) (a i) (h i) (r i)) q :=
    (Germ.id tendsto_const_nhds).add ((Zoom.Germ.const hr).smul (V.bend_germ k))
  refine ⟨fun z => g (q z),fun k => ((hh k).follow (hA.germ (hh k).val k)).congr ?_
    EventuallyEq.rfl⟩
  filter_upwards [V.pos] with i hi
  exact Eventually.of_forall fun z => by dsimp only; rw [offset_rep (P i) _ hi]; rfl


lemma View.offset_norm (V : View U P d a h y) (hr : Tendsto r U (𝓝 s))
    (hc : ∀ᶠ i in U, 0 < c i)
    (hA : BoundedJets U (sample (fun i => (P i).atR (a i) (r i)) h c A)) (n : ℕ) :
    Limited U (fun i => h i^n * c i * covNorm (P i) (restrict (P i) (A i) (r i)) n (a i)) := by
  obtain ⟨f,hf⟩ := V.offset_jet hr hA
  have hp := V.projecting
  let T := Fin n → Fin N
  let v := fun I : T => fun j => standard (I j)
  let g := fun I => ten (fun w => project d y w.2) f n (0,v I)
  let u := fun i I => h i^n*c i*cov (P i) (restrict (P i) (A i) (r i)) n (a i) (v I)
  have ht (I : T) : Tendsto (fun i => u i I) U (𝓝 (g I)) := by
    apply (ten_germ tendsto_const_nhds hp hf (tendsto_const_nhds (x := v I)) 0).val.congr'
    exact Eventually.of_forall fun i => by
      unfold u Zoom.restrict
      simpa only [smul_zero,add_zero,zoom] using ten_zoom (P i) (a i) 0 (h i) (c i)
        (fun w => A i ((P i).atR w (r i))) n (v I)
  have hm := (tendsto_finsetSum (Finset.univ : Finset T) fun I _ => (ht I).pow 2).sqrt
  apply limited (s := Real.sqrt (∑ I : T, (g I)^2))
  apply hm.congr'
  filter_upwards [V.pos,hc] with i hi hc
  simp only [u,mul_pow,← Finset.mul_sum]
  rw [← mul_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

end Corner.Roam
