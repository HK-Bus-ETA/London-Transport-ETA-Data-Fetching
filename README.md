# London Transport ETA data

GitHub Actions generates the static catalogue at 04:00 Europe/London each day and publishes it to GitHub Pages. Run **Publish London transport data** manually from Actions to refresh it on demand.

The app reads [manifest.json](https://data.londontransporteta.co.uk/manifest.json) to locate the versioned catalogue. Pages also serves bus journey times, rail waypoints and replacement bus waypoints from the TfL Journey Planner. The app requests live arrivals directly from TfL.

To generate a local catalogue, run `python3 -m pip install -r requirements.txt`, then `python3 generate_london_catalogue.py site`. Dedicated rail replacement buses use the dated timetables in [TfL’s Journey Planner timetable feed](https://tfl.gov.uk/tfl/syndication/feeds/journey-planner-timetables.zip). The generator tries both TfL hosts and keeps the last valid replacement bus archive in the Actions cache. It reads the service dates from the archive on each run. If fresh timetables are unavailable, the run publishes the regular updates and then reports a GitHub Actions failure. The failure message says whether it used cached timetables or omitted replacement buses. The workflow accepts an optional `TFL_APP_KEY` repository secret for the registered TfL quota. Without it, the generator uses its lower anonymous request rate.

The catalogue uses [TfL open data](https://tfl.gov.uk/info-for/open-data-users/). OpenStreetMap fallback waypoints use data from [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).

The daily workflow commits the public snapshot to the [`data` branch](https://github.com/HK-Bus-ETA/London-Transport-ETA-Data-Fetching/tree/data). GitHub Pages serves the root of that branch (**Settings → Pages → Deploy from a branch → data → /(root)**). For automatic deployment after each scheduled update, set the `PAGES_DEPLOY_TOKEN` repository secret to a personal access token for a repository admin with a verified email address and write access to this repository's contents. With the default Actions token, the workflow can update the branch, but GitHub Pages skips those pushes.
