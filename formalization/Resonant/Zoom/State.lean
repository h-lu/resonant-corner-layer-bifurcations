module
public import Resonant.Zoom.Gap

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}



def state (d : Data N) (a : ι → E N) (h : ι → ℝ) (A : ι → Field N) :=
  sample a h (fun i => (h i)⁻¹) (fun i => A i - d.p)

lemma View.strips (V : View l d a h y) (hd : Geometry d) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i+h i • x ∈ d.strip := by
  obtain ⟨T⟩ := collar hd
  have hn : {x | infDist x d.surface < d.r₀} ∈ 𝓝 y := by
    filter_upwards [ball_mem_nhds y hd.tube.1] with x hx
    exact (infDist_le_dist_of_mem V.base).trans_lt (mem_ball.mp hx)
  filter_upwards [V.near hn R] with i hi x hx
  have hh : infDist (a i+h i • x) d.surface < d.r₀ := hi x hx
  obtain ⟨_,_,_,hy,he,hr,_⟩ := T.local_info _ (hh.trans T.radius)
  exact ⟨_,hy,_,abs_lt.mp (hr.trans_lt hh),he⟩

lemma View.matching (V : View l d a h y) (hd : Geometry d)
    (hm : ∀ᶠ i in l, Member d B M θ (h i) (A i)) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → abs (state d a h A i x - |gap d a h i x|) ≤ B := by
  filter_upwards [V.strips hd R,V.pos,hm] with i ht hh hi x hx
  obtain ⟨z,hz,r,hr,he⟩ := ht x hx
  have h := trace_bound hi hz (abs_lt.mpr hr)
  simp only [state,sample,gap,zoom,he,Pi.sub_apply,← div_eq_inv_mul]
  rwa [abs_div,abs_of_pos hh,← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh]

lemma View.state_bdd (V : View l d a h y) (hd : Geometry d)
    (hm : ∀ᶠ i in l, Member d B M θ (h i) (A i)) : Bdd l (state d a h A) := by
  intro R
  obtain ⟨C,hc,hC⟩ := (V.gap_jets hd).bdd R
  refine ⟨|B|+C,by positivity,?_⟩
  filter_upwards [hC,V.matching hd hm R] with i hi he x hx
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (he _ hx),hi _ hx,le_abs_self B,abs_nonneg (gap d a h i x)]

lemma state_identity {i : ι} (hd : Geometry d) (hs : Solves d (h i) (A i))
    (hx : a i + h i • x ∈ d.Ω) :
    Lap (state d a h A i) x =
      state d a h A i x * state d a h A i x - gap d a h i x * gap d a h i x -
        h i * Lap d.p (a i+h i • x) := by
  have hp := (hd.mean_smooth _ (subset_closure hx)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hu := hs.2.1.1 _ (subset_closure hx)
  have hh := hs.1
  have he := hs.2.2 _ hx
  unfold F at he
  have hz : Lap (A i - d.p) (a i+h i • x) = Lap (A i) (a i+h i • x) -
      Lap d.p (a i+h i • x) := hu.laplacian_sub hp
  unfold state gap sample
  rw [sample_lap (f := A i-d.p) (hu.sub hp),hz]
  simp only [zoom,Pi.sub_apply]
  field_simp
  linarith

lemma View.state_jets (V : View l d a h y) (hd : Geometry d)
    (hm : ∀ᶠ i in l, Member d B M θ (h i) (A i)) : BoundedJets l (state d a h A) := by
  have ht : Local l (state d a h A) := (V.window hd).local_reg _ (hm.mono fun i hi x hx =>
    (interior_smooth hd hi.1 x hx).sub (hd.mean_smooth _ (subset_closure hx)))
  have hg := V.gap_jets hd
  have hp := (V.window hd).fixed (limited V.zero)
    (f := Lap d.p) (fun x hx => lap_inf (hd.mean_smooth x hx))
  apply boot ht (V.state_bdd hd hm)
  intro n ih
  refine (((ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1).sub
    (hp.2 n) ((ht.mul ht).sub (hg.mul hg).1) hp.1).congr ?_
  intro R
  filter_upwards [V.inside hd R,hm] with i hi he x hx
  exact (state_identity hd he.1 (hi _ hx)).symm

end Corner.Zoom

