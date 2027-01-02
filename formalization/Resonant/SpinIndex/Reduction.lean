module
public import Resonant.SpinIndex.Pieces

@[expose] public noncomputable section
namespace Corner.SpinIndex
open Set Filter Topology MeasureTheory JetPull OrthogonalTube TubeChart
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 470000
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r i n : ℕ} {d : Data 3} {Γ : Set (E 3)}
  {h x φ ρ a b : ℝ} {U Y : Family 3} {Z : ℝ → ℝ → E 3} {s : E 2}
  {f : Revolution} {g : Placement} {T₀ : Fin r → Cylinder} {P₀ : Feet 3 r}
  {S : Fin r → Levels} {F : Fin r → Traveling}

lemma persistence {X : Fin r → Set (E 3)} (hv : Calibrated v) (hd : Geometry d)
    (he : d.surface = ⋃ i, X i) (hp : Pairwise (fun i j => Disjoint (X i) (X j)))
    (H : ∀ i, Piece v d (X i)) : Persistence v d := by
  have hh (i) := (H i).topology hd (by rw [he]; exact subset_iUnion _ _)
  refine ⟨referenceExists v hv d hd,fun D hD U hr => selection hv hd hD hr ?_⟩
  intro Z hZ hc
  obtain ⟨i,rfl⟩ := component he (fun j => (hh j).1) (fun j => (hh j).2) hp hZ hc
  exact H i

lemma single (hv : Calibrated v) (hf : TorusFamily f) (hr : Ready v f ρ)
    (ho : WindowArea.occurs v f ρ) : SingleTorus v f ρ := by
  intro d g hd he hg
  have hP : Piece v d d.surface := ⟨_,_,_,hf,hr,hg,he⟩
  obtain ⟨hw,hs⟩ := persistence (X := fun _ : Fin 1 => d.surface) hv hd
    (Subset.antisymm (subset_iUnion (fun _ : Fin 1 => d.surface) 0) (iUnion_subset fun _ => Subset.rfl))
    (fun _ _ hh => (hh (Subsingleton.elim _ _)).elim) (fun _ => hP)
  refine ⟨hw,?_,ho d g hd he hg⟩
  intro D hD U hU
  obtain ⟨Y,hy⟩ := hs _ hD _ hU
  obtain ⟨hρ,M,L,ψ,hm,_⟩ := hr
  exact ⟨Y,hy,fun hn => index hd hf hρ hm he hg hD hn (hy.2.2.2 hn)⟩

def good (v : Normal) (f : Revolution) :=
  {ρ | Ready v f ρ ∧ WindowArea.occurs v f ρ}

lemma full (hv : Calibrated v) (hf : TorusFamily f)
    (hr : Full f.I {ρ | Ready v f ρ}) : Full f.I (good v f) := by
  obtain ⟨J,hJ,ho⟩ := WindowArea.torus_full hv hf
  refine ⟨fun _ hh => hh.1.1,?_⟩
  apply measure_mono_null _ (measure_union_null hr.2 hJ.2.2.2.1.2)
  rintro ρ ⟨hρ,hh⟩
  by_cases ht : Ready v f ρ
  · exact .inr ⟨hρ,fun he => hh ⟨ht,ho ρ he⟩⟩
  exact .inl ⟨hρ,ht⟩

lemma several (hv : Calibrated v) : SeveralTori v (good v) := by
  intro m f ρ g hf hp d hd he hg
  exact persistence hv hd he hp fun i =>
    ⟨_,_,_,(hf i).1,(hf i).2.1,hg i,rfl⟩

theorem complete (hv : Calibrated v)
    (hr : ∀ f, TorusFamily f → Full f.I {ρ | Ready v f ρ}) : TorusTheorems v :=
  ⟨good v,fun f hf => ⟨full hv hf (hr f hf),fun _ hh => single hv hf hh.1 hh.2⟩,several hv⟩

end Corner.SpinIndex
