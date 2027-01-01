module
public import Resonant.Peel.Jet

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope


lemma Jet.source (hu : Jet u) : ∃ A, Source u A := by
  let X := {w : Point → ℝ // Jet w}
  have ht (w : X) : ∃ F : Strip.Field, ∃ d : X,
      Symbol F ∧ ∀ᶠ q in Band.limit, w.1 q = F q.p + q.h*d.1 q := by
    obtain ⟨F,d,hF,hd,h⟩ := Jet.next w.2
    exact ⟨F,⟨d,hd⟩,hF,h⟩
  choose a d ha he using ht
  let r : ℕ → X := Nat.rec ⟨u,hu⟩ (fun _ => d)
  let A := fun n => a (r n)
  refine ⟨A,fun _ => ha _,fun n => ⟨_,(r n).2.poly,?_⟩⟩
  induction n with
  | zero => exact Eventually.of_forall fun q => by simp [sample,show (r 0).1 = u by rfl]
  | succ n ih =>
    filter_upwards [ih,he (r n)] with q hq ht
    rw [hq,ht,show d (r n) = r (n+1) by rfl,show a (r n) = A n by rfl]
    unfold sample
    rw [Finset.sum_range_succ,pow_succ]
    ring

lemma unique (hu : Shear.Poly u) (he : ∀ᶠ q in Band.limit, F q.p = q.h*u q) :
    F = 0 := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨C,hC,hb⟩ := hn.exists_pos
  funext p
  have ht : Tendsto (fun h : ℝ => h*(C*Shear.width p^n)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hh.mul_const (C*Shear.width p^n)
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [freq.mp he,freq.mp hb.bound,Shear.large.eventually (eventually_ge_atTop |p.1|),
    self_mem_nhdsWithin] with h he' hb' hp hh
  have hi : InBand h p := by unfold InBand; linarith [abs_nonneg p.1]
  have hg := hb' p hi
  rw [norm_weight] at hg
  rw [show F p = h * u ⟨h,p,hi⟩ from he' p hi,abs_mul,abs_of_pos (show 0 < h from hh)]
  exact mul_le_mul_of_nonneg_left hg (le_of_lt hh)

lemma compare (hu : Shear.Poly u) (hw : Shear.Poly w)
    (he : ∀ᶠ q in Band.limit, F q.p + q.h*u q = G q.p + q.h*w q) : F = G := by
  apply sub_eq_zero.mp
  apply unique (hw.sub hu)
  filter_upwards [he] with q hq
  rw [Pi.sub_apply]
  linarith


end Corner.Peel
