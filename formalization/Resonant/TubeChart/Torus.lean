module
public import Resonant.TubeChart.Normal

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


variable {δ₃ : Data 3} {Γ₃ : Set (E 3)}

lemma scale_cube (ha : 0 < a) : a = (1/a^3)^(-1/3 : ℝ) := by
  rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul ha.le]
  norm_num [Real.rpow_neg_one]

lemma Revolved.tube_eq (H : Revolved f ρ M) (hd : Geometry δ₃)
    (hs : image (Placed M g) ⊆ δ₃.surface) (hr : Realizes f ρ g δ₃.q (Lap δ₃.p)) :
    tube δ₃ (Placed M g) = sweep M g := by
  ext p
  rw [tube,Data.atR,(H.geometry hd hs hr _ _).2,H.place,sweep_eq]

theorem toroidal (hd : Geometry δ₃) (hs : image (Placed M g) ⊆ δ₃.surface)
    (hf : TorusFamily f) (hρ : ρ ∈ f.I) (hm : TorusModel ν f ρ M)
    (hr : Realizes f ρ g δ₃.q (Lap δ₃.p)) : Layout δ₃ (Placed M g) M := by
  have H := revolve hf hρ hm
  refine ⟨hm.1,hs,?_,H.periodic g,?_,?_,?_,?_⟩
  · intro x φ
    rw [(H.geometry hd hs hr _ _).1]
    exact scale_cube (H.pos _)
  · intro h
    simp [H.toroidal] at h
  · intro x hx y hy φ hφ θ hθ he
    obtain ⟨rfl,rfl⟩ := H.distinct hx hy hφ hθ he
    exact ⟨rfl,fun _ => rfl⟩
  · rw [H.tube_eq hd hs hr]
    exact sweep_smooth H.toProfile g
  · rw [H.tube_eq hd hs hr]
    exact fun _ => sweep_regular H g

theorem toroidal_summed (hd : Geometry δ₃) (hs : Label δ₃ (image (Placed M g)))
    (hf : TorusFamily f) (hρ : ρ ∈ f.I) (hm : TorusModel ν f ρ M)
    (hr : Realizes f ρ g δ₃.q (Lap δ₃.p)) (hΓ : Label δ₃ Γ₃) (hi : image (Placed M g) ⊆ Γ₃)
    {V : Family 3} (hu : Reference ν δ₃ Γ₃ V) : Summed ν M δ₃ Γ₃ V (Placed M g) := by
  rw [(revolve hf hρ hm).image_eq g] at hs hi
  exact hm.2.2.2.2.2 _ _ hd hs hr _ hΓ hi V hu


end Corner.TubeChart
